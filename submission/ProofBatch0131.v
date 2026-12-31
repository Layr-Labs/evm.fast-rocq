From Candidate Require Import ProofBatch0064 ProofBatch0100 ProofBatch0006 ProofBatch0122 ProofBatch0121 ProofBatch0034 ProofBatch0067 ProofBatch0075 ProofBatch0014 ProofBatch0007 ProofBatch0058 ProofBatch0001 ProofBatch0082 ProofBatch0062 ProofBatch0084 ProofBatch0032 ProofBatch0089 ProofBatch0000 ProofBatch0024 ProofBatch0039 ProofBatch0002 ProofBatch0123 ProofBatch0013 ProofBatch0044 ProofBatch0003 ProofBatch0098 ProofBatch0085 ProofBatch0097 ProofBatch0035 ProofBatch0012 ProofBatch0054 ProofBatch0126 ProofBatch0081 ProofBatch0036 ProofBatch0066 ProofBatch0065 ProofBatch0127 ProofBatch0125 ProofBatch0086 ProofBatch0047 ProofBatch0057 ProofBatch0080 ProofBatch0076 ProofBatch0077 ProofBatch0103 ProofBatch0083 ProofBatch0055 ProofBatch0046 ProofBatch0021 ProofBatch0120 ProofBatch0022 ProofBatch0078 ProofBatch0090 ProofBatch0025 ProofBatch0124 ProofBatch0063 ProofBatch0059 ProofBatch0011 ProofBatch0130 ProofBatch0018 ProofBatch0128 ProofBatch0040 ProofBatch0023 ProofBatch0052 ProofBatch0095 ProofBatch0096 ProofBatch0056 ProofBatch0092 ProofBatch0099 ProofBatch0045 ProofBatch0073 ProofBatch0129 ProofBatch0093 ProofBatch0094 ProofBatch0072 ProofBatch0111 ProofBatch0038 ProofBatch0071 ProofBatch0060 ProofBatch0104 ProofBatch0009 ProofBatch0043 ProofBatch0051 ProofBatch0070 ProofBatch0109 ProofBatch0026 ProofBatch0004 ProofBatch0087 ProofBatch0088 ProofBatch0102 ProofBatch0101 ProofBatch0069 ProofBatch0053 ProofBatch0010 ProofBatch0119 ProofBatch0107 ProofBatch0079 ProofBatch0105 ProofBatch0028 ProofBatch0074 ProofBatch0114 ProofBatch0113 ProofBatch0068 ProofBatch0019 ProofBatch0037 ProofBatch0005 ProofBatch0041 ProofBatch0020 ProofBatch0091 ProofBatch0118 ProofBatch0116 ProofBatch0029 ProofBatch0108.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Stdlib.Sorting Require Permutation.
Module QcbE.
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
Import QdU QZ QcNJ QcNG QcM0 Qaw QbZ Qla Qan QaF Qao QbI Qah QyX Qgy QbEz QbF0 Qcm Qtj Qqf QQ Qac Qai QJ Qab Qaj QcNW QcOg QY QN Qdm QG QdS QkR Qa0 Qas QBJ QkL Q4Z QcOj Qri.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QsN QcNG Q4Z QcNF QdS QkR Qa0 Qyq QbI QaG QcNJ Qdm QcNB QVL QcNK QcNL QcMi QkL QcND QcNA QcMY QtP QcON QcN0 QcLS QcLR QcLc QcMr QcLm QcMn QcMd QcLW Q74 QcLw QcMq QcMf.
  Lemma YihF input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->forall d e,reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeg a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(Yi9k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9e input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfF d)e YbT en ->forall w,reached YbT en Yhq w ->Yi9Y a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9d input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y6F a e msg Ea Init))). }
assert(Both:forall h,reached(YfF d)e Yc4 h ->tail_active h ->forall w last v,reached Yc4 h Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")v),last) ->Yi4I w).
{ intros h V(child&r&Stack)w last ex Sc Fault.
destruct(Yi8T d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbT en Yhq b ->evaluate(Yuy,b)=(None,s) ->Yi9K a s).
{ intros b s R RunW;exact(Yi9Z a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(Yi9m input ctxt s0 k lower a u en h Yc4 D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YE in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(Yi9n input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
}
assert(Commits:forall en branch t,reached(YfF d)e YbT en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) ->Yi9I t).
{ intros en branch t V R Arms.
refine(Yi9P input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms _).
intros w s Hit RunW.
exact(Yi9Z a w s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit)) (Ready en V w Hit)RunW). }
assert(Forget:forall en,YKN a en ev bs tx msg fence first ->Y73 en ev bs tx msg fence first).
{ intros en(p&rs&n0&b&ar&lg&bu&sp&F&A&E&L&R&S&O&N&H&B0&W&_).
exists p,rs,n0,b,ar,lg,bu,sp;repeat first[assumption|split]. }
assert(Reads:forall en w,reached(YfF d)e YbT en ->reached YbT en Yhq w ->Yi4e w ev/\Yi4h w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi8D input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Forget en(Warm Le))Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y6F a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfF d)e YbT en ->reached YbT en branch t -> (branch=gc_col \/branch=Yc4) ->Yi8Z t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi8h input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi8i w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit) (Nonce en t gc_col AtG Hit(or_introl eq_refl))(Yi9J t true(path_mapped _ _ _ _ Men Hit) (Commits en _ _ AtG Hit(or_introl eq_refl)))). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi4m w ev Mw Seed)|]].
exact(Yi5K input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;split.
{ destruct(Yi8T d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h Yc4 AtG Hit(or_intror eq_refl))(Yi9J h false(path_mapped _ _ _ _ Me AtH) (Commits en _ _ AtG Hit(or_intror eq_refl)))). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4N input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Both h AtH ActiveTail w last ex R Fault)Iw Fault). }
split;[exact Inputs|split].
- intros h AtH w last ex Act Sc Fault;exact(Both h AtH Act w last ex Sc Fault).
- exact(YiCb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
Qed.
End QcbE.
Module QcbF.
Import Qgy Qxx.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qat QZ QT Qla QaF QbI Qah QQ QbF Qac Qai QJ Qab QcVw QcVx QcOV QcW0 QtP QcOk QmM QY QN QkG QG Qri Qas.
Open Scope N_scope.
Import QlU Qau.
Import QcbE Qb1 Qi5 Qcq Qls QaQ Qcu Qb9 QbZ Qao QaU Qyq QkL Q4Z QgW QU.
Local Opaque evaluate guestAst Yi.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
  Lemma YihG input ctxt s0 k lower(a u e t:RunState)d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->YZ a bs tx msg fence first owns ->Yaw a ->Yfp a fl ev aa ak ->Ybi a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(YfF d,e)=(r,t) ->Yah r ->YJH d e ev rec/\ (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) /\ (Ycp t \/ (exists w last,reached Yz a Yio w/\evaluate(Yio,w)=(None,last) /\Yl t=Yl last)).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target R Tables Rows Child Journal At Eq Run Flow.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Tables bs tx Bs Ts)as(Fields&TxRows&_).
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybs;exact(f_equal panSem.Word(proj1 Child)). }
assert(Init:Ykv a msg 152).
{ intros h0 P0.
destruct(YyA a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybs|exact Ra]. }
pose proof(YihF input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq)as Ctx.
pose proof(proj2(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq))as Sender.
refine(conj Ctx(conj Sender _)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YiD7 input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low Me Fr Gap Ctx Run Flow)as[(((St&_) &_) &_)|(_&_&h&z&w&last&Visit&_&_&_&Sc&_&Call&Exit)].
- left;destruct(Yfo t ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))).
- right;exists w,last;exact(conj(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Sc))(conj Call Exit)).
Qed.
End QcbF.
Module QcbG.
Import Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qbf QxH Qat QBu QfK QT Qpa QU Q7s Qao QaM QaH Qcd Q6L QaE QV6 QDV Qbm QpX QbO3 Qkt Qtp QAF QQ Qus Qi0 Qac Q5f Qaq QbD Qaj Q6w QcRJ QcRL QcOP QfL Qud Qpv QlN QfU QN SiteTracker QKH Qak Qaz.
Open Scope N_scope.
Import QlU Qkf Qau QBc QcaL QrL.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Current:=(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Let FullState:=fun x=>Current x/\Yifv Reg x.
Lemma YihH(x:S):FullState x ->Current x/\Reg x.
Proof.
intros(L&y&M& (G&D&B&Low) &R).
exact(conj L(Older y x M D B ltac:(intros;now rewrite G)Low R)).
Qed.
Lemma YihI(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->FullState x ->qbb o ev rec z ->FullState z.
Proof.
intros Fr Gap G D B Keep(L&Del)Iz.
split;[exact(YiR9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After x z Fr Gap G D B Keep L Iz)|].
refine(Yify Reg x z(conj G(conj D(conj B _)))Del).
intros q H;apply Keep;intros i I;apply YqX;[exact Fr|cbn[Ykb List.In]in I;intuition lia|lia].
Qed.
Lemma YihJ(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->FullState x ->FullState z.
Proof.
intros Fr Gap E D B L.
exact(YihI x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Yp9 o x z ev rec E(proj1(proj1(proj1 L))))).
Qed.
Lemma YihK(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Ywc[64;72;184]dst val=true ->FullState x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->FullState z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof(YfxG x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YihI x z Fe Gap(proj2(Ybl _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykb]in In|-*;tauto.
Qed.
Lemma YihL(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->FullState x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->FullState z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfxF x z o ev rec r Mx Fe Gap(proj1(proj1(proj1 L)))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEe HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qaz.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9k entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YihI x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykb List.In]in I|-*;tauto.
Qed.
Lemma YihM root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcQ root h FullState site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykb List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfxE root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YihI x z Fr Gap(YfXM c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _ YbO0 r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfx0 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXL Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YihI x z Fr Gap(YfXN c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YihN root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcQ root h FullState site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At Live Enter Run Flow.
destruct(YihH x Live)as(L&G).
split;[exact(YiRE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
destruct(YEu root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yifw Reg z(YI _ _ _ _ Run Mx)(Older x z Mx D B _ Low G)).
intros k I;apply Keys;apply in_or_app;now right.
Qed.
Lemma YihO(s t:S)stmt r writers:Yjs YLU(YGn writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Current s ->Reg s -> (forall site f args,writers f=true ->YN site f args ->YhQ stmt s(fun x=>Current x/\Reg x)site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Current t/\Reg t.
Proof.
intros Check M Fe Gap Init Seed Writers Run Flow.
apply YihH.
pose proof(fun x z=>YihJ x z Fe Gap)as T.
refine(YET stmt s FullState(fun p=>YLU p||arithmetic_read_only(arithmetic_reader 5)p) (YFM(YGn writers))M(fun x z _=>T x z)_ _ Check r t(conj Init(Yifw Reg s M Seed))Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdA _(Yb2 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YLU in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXD in Rc;subst q.
exact(YihL x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YihK x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args CheckFn Here.
apply orb_true_iff in CheckFn as[Ar|CheckFn].
{ apply Yt8;exact(reader_invocation stmt s FullState f Ar T M site args Here). }
unfold YGn in CheckFn;rewrite !orb_true_iff in CheckFn.
destruct CheckFn as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Yt8.
exact(YihN stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;exact(reader_invocation stmt s FullState _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Yt8.
exact(YihM stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Yt8.
exact(YihM stmt s site f args M Fe Gap(or_intror Credit)Here).
+intros x p ls rt rv z Route L Enter Body Fl.
destruct(Writers site f args Wr Here x p ls rt rv z Route(YihH x L)Enter Body Fl)as(Post&Next).
exact(conj Post(Yifw Reg z(YI _ _ _ _ Body(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route)))Next)).
Qed.
End LocalWrite.
End TrackCache.
End QcbG.
Module QcbH.
Import QcbG QrL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qcz QuH QjN QBu QkL Q7s Qao Qbp QaE QaU QDn Qbm QaN QQ Qac Qaq QJ Qab Qaj QBc QcTl QcOP QfU QN QTF.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Live:=(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\Reg x).
Lemma YihP(x y:S):mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Live x ->Live y.
Proof.
intros M Fr Gap E D B(State&Held).
split;[exact(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x y Fr Gap E D B State)|].
refine(Older x y M D B _ _ Held).
- intros key _;now rewrite(f_equal snd E:globals y=globals x).
- intros q _;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma YihQ(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjs YLU(YGn arm)yes=true -> (forall u,reached YbT en yes u ->forall site f args,arm f=true ->YN site f args ->YhQ yes u Live site f args) ->reached YbT en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbT en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbT en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEy _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YihP pre u Mp Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YihO cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Reg Older u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap(proj1 Iu) (proj2 Iu) (ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YihP last t(YI _ _ _ _ Bind(path_mapped _ _ _ _ M Site))Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End QcbH.
Module QcbI.
Import Qan QSf QcaC Q4w Qay QgW Qca5 QcZk QcF QaC Qd2 Qca6 Qca8 QcZn QcXA Qk9 Qkf QOQ QaF Qae QfL Qar Qag Qew QbW Qau QcbG QcTl Qdw Qx1 QbS QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw Q9p QY8 QbgH QdU Qat QT QkL Q7s QcMb Qoo Qan QaF QbL Qao Qbp QaG QaE Qgy Qbm QsJ QQ Qa9 Qac QyU Qai Qaq QJ Qb0 QcOQ QBc Q6w QmM QfU QnN QY QN SiteTracker QG Qak.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YihR sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YE h ev ->empty_word h ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order(out&Init&Origin)Nib Sp Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiRH cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args Decl Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(_&_&_&Index&_).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YsY a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymg bs tx msg fence first h c addr(Yvk h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+refine(Yifj bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower Decl U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv addr _ Body Lz Addr Kc Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Rp)).
+pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ&_&ByteZ&_).
refine(YN2 dir tx(w2n arr+128)chosen c z Mx(Yow _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
*intros h0 H.
pose proof(proj1(proj1 Re))as(hh&os&fs&wm&PtrZ&_&Max&_).
unfold Yn in PtrZ,H;rewrite PtrZ in H;injection H as<-.
destruct(YfXt c z(w2n hh)rv(proj1 Mx) (ex_intro _ hh(conj PtrZ(conj(N.le_refl _)Max)))Body)as(topZ&Q&Span).
exists topZ;exact(conj Q(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*intros b len O LowZ _ watch CellZ;apply Frozen;split;[unfold YA in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
Lemma YihS sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->G h ->evaluate(before_mark gc_m1 YbT,h)=(r,t) ->YaZ r ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t/\G t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub G L Gh Run Flow.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
refine(YihO cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)h t _ r Y0V(proj1 YiCk)M Fr Gap L Gh _ Run Flow).
intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YihR sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns chosen D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub Here).
Qed.
End TrackCache.
End QcbI.
Module QcbJ.
Import Qan QcVr QcaE QcZn Qx1 Qd2 QbS QaC QcZk Qdw Qk9 QcVq Qtk.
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
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QdU Qb3 QeB Qat QT QkL Q4Z QB0 QcMm Qyq QcMd QaF Qao Qbp QaE QsJ QQ QbO QfH Qac Qai Qaq QJ Qb0 Qab QcNW QcTe QcRT QBc QcTp QcOf QmM QcOg QfU QY QN Qdm SiteTracker QG Qay.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YihT sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->YbC a log -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap Under Nib Sp Pl Bounds Room Cover Sub G branch h root Kind At(Journal&Cap) (child&Packet)site args Here x p ls rt r z Route(State&Reg&Covered)Enter Body Fl.
split;[exact(YiV7 cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YsY a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKV x child bs pl rows n bo arr tx log builder msg fence first(YiAP h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdU.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created)).
assert(Jc:YbC c log).
{ split;[exact J|].
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj2 journal_globals_fixed));exact Cap. }
destruct Bounds as(BL&LB&BA&AT&AF).
exact(covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns c z rv sender a chosen D U P Nib Sp Pl ltac:(lia)ltac:(lia)Under Visit Tc Sub Room Cover Addr Kc Jc(conj BL(conj LB(conj BA(conj AT AF))))High Body Time(conj(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg) (Yow _ _ _ _ x c eq_refl Covered))).
Qed.
End TrackCache.
End QcbJ.
Module QcbK.
Import Qat QvH Qae QcXA QcaT QcZi Qjg Qk9 QcZk QcF QsJ Qew Qag QbW Qao QcZh QbNp QcZn QcTn QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import Qbw QVL QgW Qb3 Qat QZ QT QU QkL QcLl QcLk Q74 Qla Qao Qbp QaE Qtj QsJ QQ Qha Qbn Qkz Qaq Qab QBc QcRI QcRH QmM QfL QfU QjZ QN Qau SiteTracker QaT Qae QcI.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YihU sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in YN site(strlit "warm_address")args ->YhQ(before_mark gc_m2 Yhq)s(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Bs Tx Fence Incl G Here x p ls rt r z Route(Live& (Reg&Links) &Covered)Enter Body Fl.
split;[exact(YiRM cacheTag sel ws kb a e o s ev rec bs pl rows n bo arr tx log buf msg fence first ca site args Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QVL.YoW).
{ change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y4D(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKA s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(proj1 Idx)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(row&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4c s t ev(Yq row)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&value&Entry&ExitFin&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Idx)as(Rm&Cache&IdxE).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yq row))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yid s en hp row(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4a en bs tx msg fence first ca hp row Ce SlotE H(proj1 Re))as Query.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns s en Entry(conj Reg(conj Links(YP9 s dir _ _ chosen owns Incl Covered))))as(A&B&C).
pose proof(Yiev en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns row hp ca _ value Bs Tx Fence Me A B C(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as Post.
assert(End:Yl z=Yl fin)by exact(eq_trans(eq_sym Exit)ExitFin).
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az&Bz&_).
refine(conj(conj Az Bz)(Yow _ _ _ _ fin z End _)).
destruct(YfwB en fin bs tx msg fence first row hp ca _ value owns Bs Tx Fence Me(proj1 A) (or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as(_&W&_&top&Pt&Grow).
destruct(evaluate_invariants _ _ _ _ SetCall)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)chosen en fin Me(Yow _ _ _ _ s en Entry Covered)_ Dom Byte _ _ _).
- intros h Ph;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exists top;auto.
- refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(Yh guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- intros b len O _ _ addr Cell;exact(W b len addr(Incl b len O)Cell).
Qed.
End TrackCache.
End QcbK.
Module QcbL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbOP QdU QZ Qoo Qan QaG QbI Qgy QEZ QWy Q1E QVb QcOh QnN QaL Qwd QNU Qzr Qb1 QT Qp0 QU QLX QbZ QaF Qao QAE QfE QaU Qqe QsJ QQ Qac QcME QRG Qai Qaq QJ Qab Qaj QY QN QG Qak QLi QhX Qas Q3k Qca9 Q4w Qca2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma receipt_lookup_packet_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd2 x bs pl rows n bo arr tx log builder msg fence first -> (YiDX x bs tx key \/Yec x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg(Old&X&Rx&Track).
pose proof(proj1(YiUQ(fun _ _=>False)input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiT x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame o bs tx msg fence first watch x en eq_refl(conj Old(ex_intro _ X(conj Rx Track))))as(_&Y&Ry&Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key(YCn x en _ _ _ K eq_refl eq_refl eq_refl)Arg Ien Y Ry watch Ty). }
assert(Q:YiDX en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoG x en _ _ _ _ eq_refl Tx)(YoG x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma sender_lookup_packet_watch(o:S)watch input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YE h ev ->reached(YeD op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd2 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yj h ev 112=panSem.Word pm/\ Yfxz ev(pm+n2w 32)%w/\ Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\ Ycv bs tx msg fence first x addr) ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5N op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma paid_sender_site_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YsY a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeD op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->read_watch o bs tx msg fence first watch v ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YsY a u e v fin Yb4 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6c site=true).
{ unfold Yi6c;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6n _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YX9 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcbL.
Module QcbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qbf QxH Qat QBu QfK QT Qpa QU Q7s Qao QaM QaH Qcd Q6L QV6 QDV Qbm QpX QbO3 Qkt Qtp QAF QQ Qus Qi0 Qac Q5f Qaq QbD Qaj Q6w QcRJ QcRL QcOP QfL Qud Qpv QlN QfU QN SiteTracker QKH Qak Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first watch:word 64).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Definition creation_watch(x:S):=Live x/\memory x watch=memory a watch.
Hypothesis Below:w2n watch+8<=scratchStart.
Lemma YihV(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->creation_watch x ->qbb o ev rec z ->creation_watch z.
Proof.
intros Fr Gap G D B Keep(L&Ix)Iz.
split;[exact(YiKC a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
rewrite<-Ix;apply Keep;intros i I;apply YqX;[exact Fr|cbn[Ykb List.In]in I;intuition lia|lia].
Qed.
Lemma YihW(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->creation_watch x ->creation_watch z.
Proof.
intros Fr Gap E D B L.
exact(YihV x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Yp9 o x z ev rec E(proj1(proj1 L)))).
Qed.
Lemma YihX(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Ywc[64;72;184]dst val=true ->creation_watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->creation_watch z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfxG x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YihV x z Fe Gap(proj2(Ybl _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykb]in In|-*;tauto.
Qed.
Lemma YihY(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->creation_watch x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->creation_watch z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfxF x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEe HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qaz.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9k entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YihV x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykb List.In]in I|-*;tauto.
Qed.
Lemma creation_watch_gas root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcQ root h creation_watch site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykb List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfxE root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YihV x z Fr Gap(YfXM c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _ YbO0 r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfx0 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXL Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YihV x z Fr Gap(YfXN c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YihZ root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcQ root h creation_watch site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX)Enter Run Flow.
split;[exact(YiKH a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YEu root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
rewrite<-BundleX;exact(Low watch Below).
Qed.
Lemma Yiha(s t:S)stmt r writers:Yjs YLU(YGn writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->creation_watch s -> (forall site f args,writers f=true ->YN site f args ->YhQ stmt s creation_watch site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->creation_watch t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YihW x z Fe Gap)as T.
refine(YET stmt s creation_watch(fun p=>YLU p||arithmetic_read_only(arithmetic_reader 5)p) (YFM(YGn writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdA _(Yb2 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YLU in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXD in Rc;subst q.
exact(YihY x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YihX x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yt8;exact(reader_invocation stmt s creation_watch f Ar T M site args Here). }
unfold YGn in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Yt8.
exact(YihZ stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;exact(reader_invocation stmt s creation_watch _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Yt8.
exact(creation_watch_gas stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Yt8.
exact(creation_watch_gas stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End QcbM.
Module QcbN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbfz QdU QcLz QcLy QcM8 QaF QsJ Qa9 QyU QcO3 QVb Q0p Qai QcOM QcOi QY Qri QbdG QBJ QTd Qbcx Qbcw Qbcs QZ QT QcM5 Qan Qaa Qao Qcm Q4F Qbm QNl QQ Qac QJ QcOK QN QG Qae Qad QcOL QSI QcbL QaQ Qar.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc2 Yc1 YG).
Import Qc4 Qdn Qd4 Qdl.
Lemma creation_output_region(h en:S)second msg f args size b(hp:word 64):mapped h ->YhyN h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yn en(Yac hp size) ->w2n hp<=w2n Yy ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp/\w2n msg+176<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:Yj9(Ylb(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCT(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(YpF YiCT _ h en _ _(proj1 YiCU) (proj1 M)(proj2 YiCU second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yn in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yy)with 2952790016 in*.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
unfold Yac in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
Lemma history_creation_pair(h:S)ev rec second msg watch:YhyN h msg ->w2n YG<=w2n watch ->w2n watch+8<=w2n msg+176 ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y5X(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgaY h en second _ M Layout Visit)as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yac hp size)).
{ refine(YgZl x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi60 x z h ev rec hp(Yac hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi&TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.
Lemma history_creation_setup(owns:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->QcM8.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YZ e bs tx msg fence first owns ->owns base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:YhyN e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0&os&fs&ws&_&_&Max&_&_&_&Mf&Fh&_).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:YSL ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(YiCZ watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _(history_creation_pair e ev rec d msg watch Msg ltac:(lia)WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiBq input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5W start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YsY a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5V start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCY e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLY 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymg bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YghI e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
destruct(Pass owns RX)as(Y&Ry&Incl).
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned)Cell)]]].
Qed.
End QcbN.
Module QcbO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QY8 QbgH QdU Qat QT QkL Q7s QcMb Qan QaF QbL Qao Qbp QaG Qgy Qbm QsJ QQ Qa9 Qac QyU Qai Qaq QJ QcOQ Q6w QmM QfU QnN QY QN SiteTracker QG.
Open Scope N_scope.
Import QcbL QaQ Qar QcbM QcbN.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma creation_sender_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YE h ev ->empty_word h ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed)Enter Body Fl.
split;[exact(YiJy input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YsY a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr Decl U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Mx Enter Body Fl Floor Index(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Index))))Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.
Lemma creation_watch_prefix(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->evaluate(before_mark gc_m1 YbT,h)=(r,t) ->YaZ r ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(Yiha a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r Y0V(proj1 YiCk)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QcbO.
Module QcbP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qcz QuH QjN QBu QkL Q7s Qan QaF Qao Qbp QaU QDn Qbm QaN QQ Qa9 Qac Qai Qaq QJ Qab Qaj QcOQ QcbO QcOP QfU QN QG QTF.
Open Scope N_scope.
Import QaQ Qar QcbM.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).
Lemma creation_watch_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjs YLU(YGn arm)yes=true -> (forall u,reached YbT en yes u ->forall site f args,arm f=true ->YN site f args ->YhQ yes u Live site f args) ->reached YbT en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbT en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbT en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEy _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YihW a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(Yiha a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YihW a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma creation_watch_first_cut(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached YbT h Yhq m/\P m/\evaluate(Yhq,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCk))_(reached_root _ _)Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma creation_watch_to_nonce(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h -> (forall m,reached YbT h Yhq m ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->forall site f args,YPa f=true ->YN site f args ->YhQ(before_mark gc_m2 Yhq)m(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCk as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Yhq,m)=(v,y) ->YaZ v ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(Yiha a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v YPa K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r YRb M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YihW a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End QcbP.
Module QcbQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaC Qbw QVL QgW Qb3 Qat QZ QT QU QkL QcLl QcLk Q74 Qla Qao Qbp Qgy Qtj QsJ QQ Qha QYh Qbn Qkz Qaq Qab QcRI QcRH QmM QfL QfU QjZ QN Qar Qau SiteTracker QaT Qae QcI.
Open Scope N_scope.
Import QcbM QaQ.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_warm_word(X:word 64->N->Prop)base len watch(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:let builder:=BuilderKeyBuffer buf in YZ s bs tx msg fence first X ->X base len ->YA base len watch ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yuy,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder RX Reg Cell M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4c s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yid s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4a en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(YiM en bs tx msg fence first _ X Rm(YhI s en _ _ _ _ _ X Entry RX))as Both.
destruct(Yi4b en fin bs tx msg fence first r hp ca(n2w 1)rv(fun b l=>YS bs pl rows n bo arr tx log builder fence first b l \/X b l)ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me Both(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
rewrite(f_equal memory Exit:memory t=memory fin), <- (f_equal memory Entry:memory en=memory s).
exact(Keep base len watch(or_intror Reg)Cell).
Qed.
Lemma Yihb(X:word 64->N->Prop)base len watch(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->YN site(strlit "warm_address")args ->YhQ(before_mark gc_m2 Yhq)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "warm_address")args.
Proof.
intros builder RA Reg Cell M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed)Enter Body Fl.
split;[exact(YiKB a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QVL.YoW).
{ change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y4D(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKA s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
rewrite<-Seed, <- (f_equal memory Exit:memory t=memory z).
exact(creation_warm_word X base len watch s t ev bs pl rows n bo arr tx log buf msg fence first ca(proj1(Pack X RA))Reg Cell M Fr Ev Link Tr K Created Idx Run).
Qed.
End QcbQ.
Module QcbR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw Qbf QVL QgW Qb3 Qat QT QU QkL Q7s QcLm QcMd QcLl Q74 Qoo Qla Qan QaF Qao Qbp Qah Qgy QaU Qtj QsJ QQ QbO Qac Qai Qkz Qaq QJ Qab QcRO QcRG QcbP QcbQ QmG QmM QfU QjZ QY QN SiteTracker QG.
Open Scope N_scope.
Import QaQ Qar QcbM.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import Qcab QyJ QYh.
Theorem created_alive_word input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->YZ en bs tx msg fence first X ->tracked X bs watch ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YlT x bs tx msg fence first target(Ycf en x _ _ _ _ _ _(Ya3 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Kp Kb))eq_refl(proj1 I)X(YhI en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun g=>fst g watch)Data)Mid).
Qed.
Lemma creation_alive_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKN input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
rewrite<-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch D Site Rp U P Lz Floor Index Addr Cx(YhI w en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h -> (forall m,reached YbT h Yhq m ->Yi8B m ev bs tx msg fence first ca ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->forall site args,YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)m(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8C input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(Yihb X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D RA Reg Cell WL Below U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End QcbR.
Module QcbS.
Import QcTo QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw Qbf QVL QgW Qb3 Qat QT QU QkL QcLm QcMd QcLl Q74 Qoo Qan QaF Qao Qbp Qah QaE Qgy Qtj QsJ QQ QbO Qac Qai Qkz Qaq QJ Qb0 Qab QcRO QcRG QBc QcTm QcTn QmG QmM QfU QjZ QY QN SiteTracker QG.
Open Scope N_scope.
Import QlU Qkf Qau Qcu Qcac QlO Qao Qab Qar QcZz QcXA Qk9 QcZk Qdw QcF QaC QbS Qcr Qew Qag QbW Qae Qx1 Qd2 Qay.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qat QT QU Qan QaF Qah QaE Qgy QQ QbO QbF Qac Qai Qaq QJ Qb0 QmG QY QN SiteTracker QG.
Import Q3Y QfL Qud.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcbR QgW Qb3 QcZn.
Theorem Yihc input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target(X:word 64->N->Prop)cell dir floor packet(stop:word 64)(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in YgM start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,X b len ->owns b len) ->G en ->R en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->G z/\R z.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode G R(out&Init&Origin)Nib Sp Pl Bounds Gap Room Sub Incl Reg Rx Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof Bounds as(BL&JB&BA&AT&AF).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(YifP input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At))) (reached_trans _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_intror(Ycf en x _ _ _ _ _ _(Ya3 en x _ _ _ _ _ eq_refl)Mode)) (proj1 Gx)(proj2 Gx)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Exit.
assert(Same:Yl z=Yl last)by(subst z;reflexivity).
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top&_&_&_&H&_).
split.
- apply(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(Yi0K bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+intros;now rewrite Dg.
+intros q _;exact(f_equal(fun g=>fst g q)Data).
- apply(Yow _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm&_&Bt&_).
refine(YN2 dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+intros h H0.
pose proof(proj1(proj1 Gx))as(hp&os&fs&wm&Ptr&_&Max&_).
change(Yn x h)in H0;unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_get_account_optional)x y(w2n hp)_(proj1 M)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q&Q&Span).
exists q;split;[unfold Yn;now rewrite Dg|exact(proj1 Span)].
+rewrite Dg;refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+rewrite Dg;refine(Yap(Yaf false)YhK _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+intros base len Own High _ watch Cell;rewrite<-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);refine(created_alive_word input ctxt s0 k sys en z ret lower bs pl rows n bo arr tx log buf msg fence first target owns watch D Sys Visit U P Time Sponge Ix Addr Mode(proj1(proj1 Reg))_ Whole).
split;[unfold YA in Cell;lia|exists base,len;exact(conj(Incl base len Own)Cell)].
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma Yihd sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiRN cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
exact(Yihc input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca chosen cell dir floor packet stop owns D Site Rp U P Lz Floor Index Addr Cx Under Nib Sp0 Pl Bounds ltac:(lia)Room Cover Sub(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w en eq_refl Reg) (Yow _ _ _ _ w en eq_refl Covered)Body).
Qed.
End TrackCache.
End QcbS.
Module QcbT.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import QaC Qbca Qbcd Qbcg Qb3 Qbcl Qbcp Qbck Qb9o Qat QT QU QP7 Qan Qah Qgy Qtj QQ QbO Qac Qai QJ QgS Qab QmM QfL Qpv QnN QY QN QG Qae.
Open Scope N_scope.
Import QaQ QYh QyJ Qb3p QcLf.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem deploy_checks_word X watch main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->YZ s bs tx msg fence first X ->tracked X bs watch ->memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoG s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgZ2 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4Q input ctxt s0 k a D Root)as(bs0&nib&B&Nib&Bound).
pose proof(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&BG&_).
rewrite(f_equal globals Ea:globals a=globals y),BG in B;injection B as<-.
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiM x bs tx msg fence first O X R(YhI s x _ _ _ _ _ X Ex RX))as Joined.
destruct(YgYy x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&Keep).
assert(T:tracked Both bs watch).
{ destruct Track as(W&base&len&Reg&Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite(f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep bs watch T), <- (f_equal memory Ea:memory a=memory y).
apply(YEA a b watch q(proj1 Ma));[|exact Read].
exact(YEQ input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
Qed.
End QcbT.
Module QcbU.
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
Import Qbw QbcE QbaH QVL QgW Qbca Qb3 Qat QT QU QkL QcLv QcM2 QcLm QcMd QcLl Q74 Qla Qan Qcq QaF Qao QSf Qbp QaG Qah Qgy QaU Qtj QsJ QQ QbO Qa9 QfH Qac Qai Qbn Qkz Qaf Qaq QJ Qab QcbT QyJ QYh Q4w QcRP QcRS QcbR QcPS QmM QfL Qbv QfU Qfn QnN QjZ QY QN QkG SiteTracker QG.
Open Scope N_scope.
Import QaQ Qar QcbM.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_word X watch main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->YZ en bs tx msg fence first X ->tracked X bs watch ->memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycf en e bs tx msg fence first target(Ya3 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi5r input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Ycf e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWf mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YMm e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlT e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
pose proof(YhI en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(YiFW(fun _ _=>False)input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie X RE watch Track)as Held.
rewrite(f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Sys(reached_trans _ _ _ _ _ _ Sub Post)U P Tail ltac:(lia)Sx Floor Sponge Key(YoG mid x _ _ _ _ eq_refl Bk)Ixx(YhI mid x _ _ _ _ _ X eq_refl(proj1(P1 X RE)))Track).
Qed.
Lemma creation_deploy_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKT input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YE w ev).
{ destruct(Yi4c s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YE;rewrite(f_equal globals Exit:globals w=globals endw), (YYd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKP input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKQ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf x en bs tx msg fence first ca(Ya3 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite<-Bundle.
refine(deploy_word X watch Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(YhI x en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_nonce_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D RA Reg Cell WL Below U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End QcbU.
Module QcbV.
Import Qay Qb3 Qar QcTp QcbU QYi QY4 QjQ Q1G QcXA QcZk Qdw QcF QaC QbS Qcr Qew Qag QbW Qae Qk9 Qx1 Qd2 QcZn Qtk.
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
Import Qbw QbcE QVL QgW Qb3 Qat QT QU QkL QcLv QcM2 QcLm QcMd QcLl Q74 Qan Qcq QaF Qao Qbp QaG QaE Qtj QsJ QQ QbO QfH Qac Qai Qbn Qkz Qaq QJ Qb0 Qab QcTj QcRP QcRS QBc QcTo QmM QfL Qbv QfU QnN QjZ QY QN QkG SiteTracker QG.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yihe sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub Extra Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiRQ cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YE w ev).
{ destruct(Yi4c s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YE;rewrite(f_equal globals Exit:globals w=globals endw), (YYd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKP input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKQ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf x en bs tx msg fence first ca(Ya3 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
*destruct Under as(out&Init&Path).
destruct Cx as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X(proj1(proj1 Re))RX)as Both.
pose proof(YifH en bs tx msg fence first ca wide Both(or_intror Address)Al)as Query.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct(YiLm _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide en z rv D U P Nib Sp0 Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Rp)))V Body Lz Room(fun b len H=>or_introl(Cover b len H)) (ex_intro _ ca(conj Addr Query)) (YiLn _(or_introl eq_refl)en lower bs tx msg fence first wide ca Mx ltac:(left;apply Cover;left;left;left;left;auto)ltac:(left;apply Cover;left;left;right;auto)Addr Query) (conj Both(proj2(proj1 Re))) (proj2 Re))as((Tables&Cat) &Links).
exact(conj(conj(YdZ z bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)Links).
*destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)chosen en z Mx(Yow _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
-- intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YhV(Yh guestFn_account_deployable)en z(w2n hp)_(proj1 Mx)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&Pt&Span).
exists top;exact(conj Pt(proj1 Span)).
-- refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- refine(Yap(Yaf false)YhK _(Yh guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- intros b0 len O High _ watch Cell.
destruct Bounds as(BL&LB&BA&AT&AF).
refine(deploy_word owns watch Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(proj1(proj1 Re))_).
split;[unfold YA in Cell;lia|exists b0,len;exact(conj(Sub b0 len O)Cell)].
Qed.
End TrackCache.
End QcbV.
Module QcbW.
Import Qan QcOQ Qbm Qaj QcbH QcbG QcbI QcbJ QcbK QcbS QcbV QcZn Qdw Qx1 Qd2 QbS QaC QcTm Q7s QcVq Qtk.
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
Import HostMemory.
Import extra.
Import QY8 QgW QdU Qat QT QU QkL Q4Z QcMm Qyq QcMd Qla QaF Qao Qbp QaE QaU QQ QbO Qac Qai Qaq QJ Qb0 Qab QcNW QcTe QcRT QBc QcTp QcOf QmM QcOg QfU QY QN SiteTracker QG Qay.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem Yihf sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YbC a log ->G en ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x in Q t \/exists m last,reached YbT en Yc4 m/\Q m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last/\ (exists child,YIZ m child msg) /\ (forall site args,YN site(strlit "increment_nonce")args ->YhQ(before_mark Ytf Yc4)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y73 en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbT en Yhq w ->YiDS msg a w ev).
{ intros w At;exact(proj2(YiDU input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg).
{ intros branch h At Kind;refine(YiDR msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDT msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
pose proof(YihT cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen D Work High Before After U P Site R Body Low M Fr Gap Under Nib Front Pl Bounds Room Cover Sub)as Nonce.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCk as(_&Short&Reads&Inc).
pose proof(YihQ cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older en)as Stage.
destruct(Stage _ _ _ _ _ en t r(fun _=>false)M Fr Gap C1(fun y v=>YihS cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first y v cell dir floor packet stop owns chosen D Work Before After U P Site R Body Low M Fr Gap Target Floor Order Under Nib Front Pl Bounds High Room Cover Sub Init Held)Short ltac:(intros x _ site f args Bad;discriminate Bad)(reached_root _ _)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
pose proof(proj2(Yi8C input ctxt s0 k lower a u en m ev bs tx msg fence first D U P Site R Body Low M Sender Visit)ca Arg Key Link)as ReadSeed.
pose proof(path_mapped _ _ _ _ M Visit)as Mm.
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Yhq,m)=(v,y) ->YaZ v ->Q y).
{ intros y v.
refine(YihO cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older m y _ v YPa Reads Mm Fr Gap(proj1 Im) (proj2 Im)_).
intros site f args Name Here.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct ReadSeed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&L&T&K&C&_).
exact(YihU cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(w2n stop-w2n packet)owns chosen Before After Mm Fr Gap L T K C ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)ltac:(apply Cover;left;right;auto)Sub Here).
- apply bool_decide_spec in A;subst f.
exact(Yihd cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen D Work Before After U P Site(reached_trans _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here).
- apply bool_decide_spec in B;subst f.
exact(Yihe cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen D Work Before After U P Site(reached_trans _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here). }
destruct(Stage _ _ _ _ _ m last r YRb M Fr Gap C2 Prefix Inc ltac:(intros x A site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f;exact(Nonce gc_col x gc_col(or_introl(conj eq_refl eq_refl))A Journal(Contract _ _ A(or_introl eq_refl))site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Tail&Final)].
- left;exact(YihP cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older last t(YI _ _ _ _ Rest Mm)Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal memaddrs Exit)(f_equal be Exit)Done).
- pose proof(Contract _ _ Hit(or_intror eq_refl))as Facts.
right;exists y,z;refine(conj Hit(conj Iy(conj Tail(conj(eq_trans Exit Final)(conj Facts _))))).
exact(Nonce Yc4 y _(or_intror(conj eq_refl eq_refl))Hit Journal Facts).
Qed.
End TrackCache.
End QcbW.
Module QcbX.
Import QcVs QcbW QcbH QcbG QcZn Qdw Qx1 Qd2 QbS QaC Qan QcVq Qtk.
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
Import HostMemory.
Import extra.
Import QgW QLm Qcz QuH Qat QBZ QjN Qku Qlm QqG QT QU QkL Q7s Q4Z Qyq QcLW QkW Qaw Qla QaF Qao Qbp Qah QaE QaU QDn Qbm QaN QQ QfH Qac Qai Qgq Qaq QJ Qb0 Qab Qaj QcRV QBc QcVr QcOT QmM QfU QY QN QkG SiteTracker QG Qay QTF Qox.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Lemma Yihg sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->owns packet bytes ->w2n msg+176<=w2n packet ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in YhQ(before_mark mark body)h(fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here Owned Room G x p ls rt r z Route(State&Reg)Enter Body Fl.
split;[exact(YiV9 cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args D Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSf(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
refine(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room x z(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R'))Dom Byte _ Keep Reg).
intros key I;rewrite Gm,FLOOKUP_UPDATE;vm_compute in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
Qed.
Theorem Yihh sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YbC a log ->G en ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=fun x=>Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x in Q t \/exists h z w last v,reached YbT en Yc4 h/\Q h/\Yl t=Yl z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yio w/\Q w/\ evaluate(Yio,w)=(v,last) /\Yl t=Yl last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start builder Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(Yihf cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub Journal Held Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Q pre).
{ intros pre v Prefix Good.
refine(YihO cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older h pre _ v YUJ YiCu Mh Fr Gap(proj1 Bank) (proj2 Bank)_ Prefix Good).
intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(Yihg sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ytf Yc4 site args cell dir floor packet(w2n stop-w2n packet)owns chosen D Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here Owned Room). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ytf(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbT en(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yio(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEy _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YihP cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older z t(YI _ _ _ _ Rest Mh)Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YihP cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older pre w(YI _ _ _ _ Exec Mh)Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiCv w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End QcbX.
Module QcbY.
Import QaC Qtk Qda.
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
Import alist.
Import extra.
Import Qlt QbdG QC9 QTd Qbcx Qbcw Qbcs QGb QcM5 Qan Qao QbI QaE Qcm QQ Qac QfL Qpv QN Qae Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau QcaJ QcZn QcaL Qat Qab QJ QN.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Context(cell dir packet:word 64)(floor bytes:N)(owns chosen:word 64->N->Prop).
Let Reg:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen.
Definition Yihi(x:S):= (((Ylk e x ev ev ev ev ev ev rec watch/\ (Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot e x bs tx/\Yifv Reg x)) /\ Yad x ev/\Y7 x) /\record_words e x rec).
  Lemma Yihj second early: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs<=w2n arr+128 ->w2n rec<=w2n watch ->mapped e ->Yb5 e Yc2 Yc1 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y5X(creation_cut early second)e(Yihi).
Proof.
intros Sub Low Level M Layout Floor Fe Gap Front Before After.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as((((_&Cell) &Ix&Snap&Del) &Buf&Ga) &Words).
destruct(YgYj x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YJu cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qlt.Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:Qda.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ycg e x z bs tx Snap(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
assert(Next:Reg z).
{ destruct Del as(y&My& (Gy&Dy&By&Wy) &Init).
destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Yifs y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp _ chosen My Sub Low _ Init T Al Span _ _ _ _).
- unfold Yn in*;now rewrite<-Gy.
- intros key A;rewrite<-Gy;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- now rewrite Dom,Dy.
- now rewrite Byte,By.
- intros q Lo End;rewrite Keep,Wy;try reflexivity;change(w2n Yy)with scratchStart in Span;lia. }
pose proof(YI _ _ _ _ Run Me)as Mz.
refine(conj(conj(conj(conj Empty Cz)(conj Iz(conj Sz(Yifw Reg z Mz Next))))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(YgaY e en second _ M Layout(YgZZ early second e en f args Visit))as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgZl x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QcbY.
Module QcbZ.
Import Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QBJ Qbbt Qbcs QdU QQh Qat QcM8 Qao QaE QaU QfJ Qqe QQ QbF Qaq QJ Qab Q1S QcR8 QcVu QcVt QmM QAC QcR7 QfL Qud QN QG Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcVv QcbY QcZn QcaL QQ.
Lemma Yihk sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet bytes(owns chosen:word 64->N->Prop):owns packet bytes ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->Yihi cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yihi cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen z.
Proof.
intros Owned Room Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap&Del) &Buf&Ga) &Words)Enter Body Fl.
set(Reg:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen).
pose proof(Yifx Reg(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room)x Del)as Live.
destruct(YiUp x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:Yfk x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(Yif6 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room cacheTag start x z x ev rec ws kb sel site args p ls rt r Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as(_&Next).
assert(Empty:Yfk e x ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(expand_create_bundle cacheTag sel ws kb start e x z site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf Before After Cs Root Here Mx Fr Gap Clear(conj(conj(conj(conj Empty Cell)(conj Bundle Snap))(conj Buf Ga))Words)Enter Body Fl)as(((Watch&Pin&Step) &Placed) &Rec).
exact(conj(conj(conj Watch(conj Pin(conj Step(Yifw Reg z(YI _ _ _ _ Body Mx)(Next Live)))))Placed)Rec).
Qed.
End TrackCache.
End QcbZ.
Module Qcba.
Import Qan QSf QcaC Q4w Qay QgW Qca5 QcZk Qdw QcF Qx1 QbS QaC Qd2 Qca6 Qca8 QcZn QcXA Qk9 Qkf QOQ QaF Qae QfL Qar Qag Qew QbW Qau.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QdU Qat QT Qoo QaF Qao QaE Qgy Qqe QsJ QQ Qac QWy Q1E QVb Qai Qaq QJ Qb0 Qab QmG Q3k QfL QY QN QG Qak.
Open Scope N_scope.
Import QlU Qkf Qau QBJ QdU Qat QT QcLz QcLy QcM4 QcM8 Qoo Qan QaF Qao QaE Qgy Q4F QsJ QQ Qa9 Qac Q0p Qai Qaq QJ QbD Qb0 QcVt QmM QY QN QG Qak.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcVu QcbY QcaL Qdw.
Lemma Yihl X q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in YcQ(creation_prefix false)e(Yihi cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here(out&Init&Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G x p ls rt r z At((( (Watch&Cell) &Seed&Snap&Del) &Buf&Ga) &Words)Enter Body Fl.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
destruct(YiVD cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here x p ls rt r z At(conj(conj(conj(conj Watch Cell)(conj Seed Snap))(conj Buf Ga))Words)Enter Body Fl)as(((WatchZ&Pin&Step) &Placed) &Rec).
destruct(Yifx G(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel Owned Room)x Del)as(Reg&Covered).
destruct Scan as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YsY a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi5V start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(YI _ _ _ _ Body Mx)as Mz.
refine(conj(conj(conj WatchZ(conj Pin(conj Step(Yifw G z Mz _))))Placed)Rec).
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+refine(Yifj bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv key _ Body Time Addr Key Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ&_&ByteZ&_).
refine(YN2 dir tx(w2n arr+128)sel c z Mx(Yow _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
*intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YfXt c z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(topZ&Q&Span).
exists topZ;exact(conj Q(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*intros b len O LowZ _ addr CellZ;apply Frozen;split;[unfold YA in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
End TrackCache.
End Qcba.
Module Qcbb.
Import Qtk Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QBJ Qbbt Qbcs QdU QQh Qat QcM8 QkW Qaw Qd3 Qd5 Qan QaF Qao QbI Qah QaE QfJ QbEz Qcm Q4F Qbm Qtj Qqe Qqf QQ Qa9 QbF Qac Qai QJ Qb0 Qab Qaj Q1S QcR8 QcVu QcVt QmM QAC QcR7 QfL Qud QY QN QG Qri Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcbY QcbZ Qcba QcaL QcZn Qdw Qx1 Qd2 QbS QaC Qay.
Lemma Yihm X ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb X ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in G e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeN ev rec q ->Ye3 ev rec q ->cellP e ev rec q(memory e q) ->Yihi cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub0:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len)by(intros;apply Cover;now left).
assert(LowArr:w2n bs<=w2n arr+128)by(destruct Bounds as(A&B&L&_);lia).
set(Layout:=fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qda.account_snapshot e x bs tx/\Yifv G x).
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap&Del);split.
- exact(Yvv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- split;[|exact(Yify G x z(proj1 D0)Del)].
destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ycg e x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Old Dom Byte Below)). }
refine(YgZa e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(Yihj cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel d false Sub0 LowArr Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(Yihk cacheTag X ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet(w2n stop-w2n packet)owns sel Owned Room Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(Yihl cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet stop owns sel D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here Under Nib Sp Pl Bounds KeyGap Room Cover Sub).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfk e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(conj(Yji e bs tx)(Yifw G e M Reg))))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma Yihn sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in G e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Ydh cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a pre bs tx/\G pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YkJ e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydy in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yihm sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub Reg pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap&Del) &_) &_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
split;[exact Stored|split].
- exact(Ycg a e pre bs tx(Yd3 a a e bs tx Ea(Yji a bs tx))Snap).
- exact(Yifx G(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)pre Del).
Qed.
End TrackCache.
End Qcbb.
Module Qcbc.
Import Qcan QcOV Qb9 QbZ Qwf QkG QcbX Qcbb QcZn QcZk Qk9 Qdw Qx1 Qd2 QbS QaC QbyG Qbmx Qda Qtk.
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
Import HostMemory.
Import extra.
Import QZZ QgW QzQ QKa QdU QGb QLm Qat QZ QU QkL QcMY Q4Z QWZ Qd5 Qla Qan QaF QbI Qah QGa QaE QaU QfJ QSL Qbm Qtp Qtj Qqe QQ QbF Qac Qai QJ Qb0 Qab Qaj QcOl QcRB QBc QcVs Q6w QcVv QtP QmM QBa Q8r QfL QeK QY QN QG Qay Qri Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yiho sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->w2n(YD bs)+64<=w2n log ->YbC a log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YJH d e ev rec ->evaluate(YfF d,e)=(r,t) ->Yah r -> (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let Reg:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Reg e ->Reg t/\Ycp t.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender Under Nib Sp Pl Bounds Room Cover Sub Reg Held.
pose proof Ctx as(_&_&Setup).
assert(Shift:forall x y,Yl y=Yl x ->Reg x ->Reg y).
{ intros x y Eq(R&C).
exact(conj(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y Eq R) (Yow _ _ _ _ x y Eq C)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yihn cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Under Nib Sp Pl Bounds High Room Cover Sub Held)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(Place:forall x:S,YaB x ev rec ->Ycp x).
{ intros x St;destruct(Yfo x ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
assert(ErrStack:forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
{ intros ex E0.
destruct(YiD7 input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low Me Fr Gap Ctx Run Flow)as[(((St&_) &_) &_)|((val&H) &_)].
- exact(Place t St).
- congruence. }
pose proof(YiJu root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRe e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- split;[exact(proj2(proj2(EarlyB t _ Early eq_refl)))|].
destruct(Setup t _ Early eq_refl)as(((St&_) &_) &_);exact(Place t St).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YPD a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre&Gpre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(Yd3 a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(YbT,en)=(rr,mid) ->Yah rr ->Reg mid/\ (YaB mid ev rec \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) /\Ycp mid) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(Yihh cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Under Nib Sp Pl Bounds Room Cover Sub Journal(Shift pre en Eq Gpre) (conj Init(conj Ben Sen))BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yq1 rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDf input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1(proj1 Live)))))Call Rest F)as Launch.
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(YigS cacheTag sel ws kb input ctxt s0 k lower a u w last e v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen D U P Nib Sp Pl Front Bundle Under(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Body Low(proj1 Journal)Bounds High Sub Room Cover Fr Gap(proj1 Iw) (proj2 Iw)Launch Test ChildCase)as(Done&Placed).
split;[exact(Shift last mid Exit Done)|right].
destruct Cases as[(H&Ret)|(_&Bad)].
- left;exact(conj Ret(registered_stack_frame last mid Exit(Placed H))).
- now right. }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+exact(conj(Shift mid t Back(proj1(Step _ Throw eq_refl))) (ErrStack err eq_refl)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWZ.frame_set_var mid _ val _).
enough(Reg w/\Ycp w)as(Rw&Pw)by exact(conj(Shift w t Back Rw)(registered_stack_frame w t Back Pw)).
destruct(Step _ Call Logic.I)as(Gmid&Alt).
pose proof(Shift mid post F Gmid)as Gpost.
destruct Alt as[St|[(E&Sw)|(ex&E)]].
*assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(Yey mid post ev rec(f_equal(@Yx _)F)St)as(Stack&Bank&Record).
split;[|exact(Place w(Y09 _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Bank Record Tail Go))].
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Tail Go)as Refund.
destruct(YhHo post w Refund)as(Dom&Byte&Keys).
exact(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(Cover _ _(or_intror(conj eq_refl eq_refl)))Room post w Mp Dom Byte Keys(Ygwc post w Refund)Gpost).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t post w _ Hs Tail)as(ret& ->).
assert(Ew:Yl w=Yl post)by(rewrite(QGa.started_skip post w ret Hs Tail);reflexivity).
exact(conj(Shift post w Ew Gpost)(registered_stack_frame mid w(eq_trans Ew F)Sw)).
*discriminate E.
Qed.
End TrackCache.
End Qcbc.
Module Qcbd.
Import QcaI QcaM QcaP QcZX QFh QbdZ Qbg6 Qb3 QA3 QxH QDI QFp QbgF Qbg9 Qjd Qan Qaa QbK QaW Qaj QmM QNw QcW6 QNx QNm Qud Qpv Qcaf Qcag Qcah QHo QGQ QdU Qat QT QaF Qbj QaG Qqe QQ QbO QbF Qac Qai Qb9 QJ Qab QJp QAC QIp QfL QY QN Qdm QG Qld Qas Q4j Qcai Qcak Qcal QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Qah Q0J QcaS QcZn QcaV Q1F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 Qb3 QTq Qat QbS8 QZ QT QcLr Q3j QLX QbZ Qan QaF Qaa Qao QcMB Qqe QOQ QQ QbO QbF QbS7 Qac Qai Qb9 QJ Qab Qaj Q1m QcVo QAC QcRj QcRn QfL QY QN QG QCE Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yihp input ctxt s0 k lower(s en t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n ws ->YH ev ->w2n rec+104<=w2n ev -> (forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in let builder:=BuilderKeyBuffer buf in reached Yz s Ybm en ->lower<=clock t ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->YZ4 en en bs tx msg fence first ->YgxP en t rec ->YaB en ev rec ->Y7 en ->Ypu en ev rec ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->G en ->G t/\Ycp t.
Proof.
intros bytes D start(o&Out&Path)Nib Sp Pl Bounds Cover U P Front Parent Sep Incl Room G builder Main Time Launch T J Rows Layout Stack Arena Between Seed Init.
pose proof(reached_trans _ _ _ _ _ _ Path Main)as Origin.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(CutTime:lower<=clock(snd(evaluate(Ybm,en))))by(rewrite Launch;exact Time).
split.
2:{ refine(Yies input ctxt s0 k lower en t ev rec D M Root U P CutTime Me Arena Parent Sep Stack Between(YgbX false en t ev rec(proj1 Me)Arena Parent Sep Stack Between Logic.I Launch)_).
destruct Rows as(from0&to0&H);exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,from0,to0;exact(conj T(conj J H)). }
destruct Layout as(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals).
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(Dt&_&Bt&_).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Started:G final).
2:{ refine(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room final t(YI _ _ _ _ Run Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi))) (fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(Yifr bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns sel Owned Room entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ CutTime(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi4 en en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me eq_refl Di Bi At Keys Older Args Rows T J)as(_&Te&Je&sender&recipient&From&To&A&C).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:G p).
{ refine(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room en p Me(eq_trans(f_equal(@memaddrs 64 _)E)Di) (eq_trans(f_equal(@be 64 _)E)Bi)_ _ Init).
- intros key I;rewrite(f_equal globals E:globals p=globals entry);exact(Keys key I).
- intros a B;rewrite(f_equal memory E:memory p=memory entry);apply Older;lia. }
destruct Seed as(_&item&ad&inner& (Placed&Cache) &_).
destruct(Ylq en ws bs item(proj1 Cache)Placed)as(_&Bound).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry),Globals by(cbn;tauto);exact World. }
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
rewrite Body in TimeP;cbn[snd]in TimeP.
pose proof Bounds as(BL&LB&BA&AT&AF).
refine(Yig0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned Room input ctxt s0 k p z child(cr+n2w 103)%w lower r ws D Visit Act Fr ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High;exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals E).
exact(Yig5 buf cell dir floor packet stop owns sel input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))Nib Sp Pl Bounds Room Cover Incl Initial Body TimeP Act Fr(eq_trans(Cells _ _)Ptr) (Yeg entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)Te)ltac:(now rewrite H) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)).
Qed.
End TrackCache.
End Qcbd.
Module Qcbe.
Import QPE Qcaf Qcag Qcah QgW QHo QGQ QdU Qat Qb1 QT Qd5 QaF Qbj QbR QaG QfE QbI QaU Qqe QQ QbO QbF Qac Qai Qb9 QJ Qab QJp QAC QIp QfL QY QaL QnA QN Qdm QG Qld Qba QhX Qas Q4j Qcai Qcak Qcal Qhv QiA QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Q0J Qb0 Qay QcaS QcZn QcaV Q1F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ Qd5 Qan QaF Qao QbR QfE QbI QcMB QaU Qqe QOQ QQ QbO QbF QbS7 Qac Qai Qb9 QJ Qab Q1m QcVo QAC QcRj QcRn QfL QY QaL QN QG QCE QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yihq input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y7 s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout s ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall b len,sel b len ->X b len) -> (forall en mid,reached Yz s Ybm en ->lower<=clock mid ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->YZ4 en en bs tx msg fence first ->YgxP en mid rec ->YaB en ev rec ->Y7 en ->Ypu en ev rec ->Layout en ->G en ->G mid/\Ycp mid) ->G t/\Ycp t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_&_&Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Journal InX Push.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:Y7 h)by(change(Y7(Yl h));rewrite Eq;exact Arena).
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YigJ cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Buf Ah Arena Incl Room(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2 Targ InX)as Prefix.
refine(YigK cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time ltac:(tauto)Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&R&L);exact(conj Bank(conj Q R)).
- intros pre v en mid val E(tgt&Path0)Data0 Ret Reach Act Same0 Call End Args Live(Q&Reg).
pose proof(proj2(proj2(proj2(Prefix pre None E I))))as LogEq.
pose proof(eq_trans Data0(eq_sym Same0))as Data.
pose proof Live as((Ex&Obs) &_).
pose proof(Yey pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Ypu en ev rec).
{ intros p Cell;apply(YQo s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yj s ev 88=panSem.Word p). rewrite<-(f_equal(fun x=>Yj x ev 88)Eq:Yj h ev 88=Yj s ev 88),<-LogEq.
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaI en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yqp s en ev rec _ _ Chain(proj1(YqF _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(Ga:Y7 en).
{ unfold Y7,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)). }
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
destruct(YigL input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal h Hit Eq pre E(proj2(proj1 Reg)))as(Tables&LogName&Key).
assert(Knd:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Knd(path_mapped _ _ _ _ Ms Hit)Fr Ev Path0 Data0 Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data0))as Same.
destruct(evaluate_invariants _ _ _ _ E)as(D0&_&B&_).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros other R.
refine(Yjg pre en bs tx msg fence first other R _ _ _ _).
- rewrite D0;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybw en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:YZ4 en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
assert(Heap:YlP pre en).
{ refine(conj(f_equal snd Same)(conj _(conj _ _))).
- rewrite D0;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst Same:memory en=memory pre). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ St Ga Log(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Heap Q) (Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre en(YI _ _ _ _ E(path_mapped _ _ _ _ Ms Hit))Heap Reg)).
refine(YgxR en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Log _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qcbe.
Module Qcbf.
Import Q4j Qcai Qcak Qcal Qhv QiA QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Q0J Qb0 Qay QcaS QcZn QcaV Q1F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ Qd5 Qan QaF Qao QbR QfE QbI QcMB QaU Qqe QOQ QQ QbO QbF QbS7 Qai Qb9 QJ Qab Q1m QcVo QAC QcRj QcRn QfL QY QaL QN QG QCE QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yihr input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y7 s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout s ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->G t/\Ycp t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_&_&Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:Y7 h)by(change(Y7(Yl h));rewrite Eq;exact Arena).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YigM cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Bh Ah Arena Incl Room(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2)as Prefix.
refine(YigP cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time Kind Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&R&L);exact(conj Bank(conj(conj Q R)L)).
- intros pre en mid E Data At Args Launch Live(Q&Reg)LogEq Ret Fin.
pose proof Live as((Ex&Obs) &_).
pose proof(Yey pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Ypu en ev rec).
{ intros p Cell;apply(YQo s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yj s ev 88=panSem.Word p). rewrite<-(f_equal(fun x=>Yj x ev 88)Eq:Yj h ev 88=Yj s ev 88),<-LogEq.
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaI en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yqp s en ev rec _ _ Chain(proj1(YqF _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
exact(YigO cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D(reached_trans _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N(proj1 Work)ltac:(lia) (fun b len W=>Cover b len(or_introl W))Q Reg).
Qed.
End TrackCache.
End Qcbf.
Module Qcbg.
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
Import QBG QPE QT Qag QU QSw QfX Qcl QaF QbL Qao QaG QaU QQ Qbd Qac QaA Qcp Qaq QJ QaW Qab QrL QgM QN QJV QbFZ SiteTracker Qap.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section History.
Context {F:Type}(s:state 64 F)(watch:word 64)(P:state 64 F->Prop).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Below:w2n watch+8<=scratchStart.
Hypothesis Transfer:forall x y,YlP x y ->P x ->P y.
Let Step:=fun x=>P x/\memory x watch=memory s watch.
Lemma watch_move x y:YlP x y ->Step x ->Step y.
Proof.
intros A(I&W);split;[exact(Transfer x y A I)|].
exact(eq_trans(proj2(proj2(proj2 A))watch Below)W).
Qed.
Lemma Yihs(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply watch_move;apply(Yfe1 x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition Yiht main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YN7 ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.
Theorem Yihu main(start t:state 64 F)lower ev rec:mapped start ->Ya6 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Step s ->Yiht main start lower ->evaluate(Yz,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yah r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgPL h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _;exact(watch_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(Yihs s h Eq Seed). }
set(op:=255)in Fetch.
assert(Kind:List.In op YfYp)by(right;now left).
set(Q:=fun y:state 64 F=>Step y/\YE y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=YaY s(n2w op)).
pose proof(Yix main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Yihs x y SF W)|].
unfold YE,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvm op))h ->Yl h=Yl s ->evaluate(Yh(Yvm op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YE in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvm op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvm op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en z op _ _ ret(YVZ op Kind) (YVY op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en z op _ _ exn(YVZ op Kind) (YVY op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(proj2 Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
rewrite(f_equal(@memory 64 _)Fin:memory t=memory last).
exact(eq_trans(Words watch ltac:(lia))(proj2 Qz)).
Qed.
End History.
End Qcbg.
Module Qcbh.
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
Import QCN Qjr QBK QA3 QIJ QIh QdU Qb3 Qih Qgf QeB Qat QT Qag QU Qaw Qan QaF QaV Qah Qa8 Qni QaE Qxn Qce Qbg QQ Qa9 Qac Qai Qdh Qaf QsM QJ Qb0 Qab Qaq Qaj QmG QFC QHx QY QN Qdm SiteTracker QG Qay Qbx.
Import QEF QcaO QfL Qar QaQ Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem move_placed_word(X:word 64->N->Prop)base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya5 start ws ->YsA log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->YZ en bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->Step t/\YZ t bs tx msg fence first X/\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low EndWatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Pro RX Reg Cell Low ltac:(lia)EndWatch Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as(_&Own&Word).
split;[|exact(conj(Own X RX)Word)].
exact(YiUE input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YHm _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem history_destruction_transfer_region input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(Gap:YsA log inner item).
{ intros b0 size0 c size[(-> & ->)|(q&I&Seg)]Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0(or_intror(or_intror Piece))Seg)as Away.
unfold YU in*;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address(w2n tx)kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)RR(YI1 bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After x y eq_refl(conj Rs Pl)) (Ya3 x y _ _ _ _ _ eq_refl X Rt)Reg Cell Low EndWatch)as((Rnew&Pnew) &Rz&Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.
Theorem Yihv input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch.
exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work Reg Cell Low(or_introl EndWatch)).
Qed.
End Qcbh.
Module Qcbi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QgW Qbi2 QdU Qb3 Qih Qat QT QU Qan QaF QaE Qgy QQ Qa9 Qac Qai Qaq QJ Qb0 Qab QmG QnN QY QN SiteTracker QG.
Import QcVI Q4w QcOh QcPS QfL QYh QyJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem history_destruction_getter input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcD bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
destruct(YiTz input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first(w2n tx)ws item inner D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound(conj Rs Pl))as((Rnew&Pnew) &_).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YgnC input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
assert(Query:YiDX y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(YlT y bs tx msg fence first key(Ycf x y _ _ _ _ _ _(Ya3 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
pose proof(YhI x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+exact(proj1(YiFW X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Bound Sponge key Query A I X Ry)).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Bound Sponge key Query A I X Ry).
Qed.
End Qcbi.
Module Qcbj.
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
Import QbYB QbZ7 Qbkj QBG Qex Qci QZ QT QGI Qcl Qao QfI QaG QAJ QQ Qjs Qac Qbn Qaq QJ QmG QeK QN Qau SiteTracker Qc2 QiN Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QaQ.
Lemma Yihw {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret(X:word 64->N->Prop) (watch:word 64):YZ x bs tx msg fence first X ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->mapped h ->YE h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcC s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yj s ev 136=Word tab ->forall a,YyM s tab ev a ->memory x a=memory s a) ->YgD x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->memory t watch=memory x watch.
Proof.
intros RT Low M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2p _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf0 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qex.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgT 136)=Some(ValWord d))in Arg.
rewrite(Ye1 x ev 136 tab Eu(Ycm x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YG3 s x y tx msg Step(YN3 x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct RT as(ptr&old&fresh&warm&Now&_&_&_&TF&FM&MF&FH&_).
refine(Ygrp s y t ev tx msg hp watch tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run _ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
End Qcbj.
Module Qcbk.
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
Import Qjr QbZ4 QBG QbZ3 Qbl7 QbYL QbiB QbiD QdU Qb3 QJN QbiJ Qih Qat QZ QT Qag Qcl Qan Qnn QaF QfI QaG Qah QcLA QaE QQ Qa9 QbF Qac Qai QJ QcVH QFC QY QnA QN Qar Qdm Qau SiteTracker QG.
Import Qcbj QfL QbiK QmG Qab Qaq QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yihx input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rx&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yau(YcK s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcK s ev p len ->forall c sz,YV item c sz ->YU p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycc s x bs tx msg fence first).
{ refine(YgRr h x site args(fun u=>Ycc s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rtmp.
refine(Yjg u w bs tx msg fence first owns(Pre owns Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rtmp.
exact(proj1(Ygsf input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKY input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygnm input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfa s u y _ _ _ _ _ Pre(Ya3 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi2s input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y12 input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
split.
- split.
+exact(proj1(Ygnp s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call)Prev X R0).
+destruct(YiTw s h x z pl rows n bo arr log buf address(w2n tx)kb ws item inner ev rec tail bs tx msg fence first hp site args body ls rt v Before After SepRows SepCache Prev(conj Rs Pl)Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call)as((Rnew&Pnew) &_).
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(Yihw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v X watch Rx Low Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call).
Qed.
Theorem Yihy input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low.
exact(Yihx input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log R0 Incl(or_introl Low)).
Qed.
End Qcbk.
Module Qcbl.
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
Import Qjr QBG QbZ3 Qbl7 QbYL QbiB QdU Qb3 QJN Qih Qat QZ QT Qag Qcl Qan Qnn QaF QfI QaG Qah QaE QQ Qa9 QbF Qac Qai QJ QmG QFC QY QN Qar Qdm Qau SiteTracker QG.
Import QcVM QfL QbXG Qbl8 QbiJ Qab Qaq QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yihz input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yau(YcK s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcK s ev p len ->forall c sz,YV item c sz ->YU p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
destruct(YiU5 input ctxt initial k address(w2n tx)kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here(conj Rs Pl)En Call Bound)as((Rnew&Pnew) &_).
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKY input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygsf input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Ycc s y bs tx msg fence first).
{ intros owns RT;exact(Ya3 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns RT))). }
split.
- split.
+exact(Ygnm input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Visit Fr Ex Packet Res Header Pre Call X R0).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- destruct Rt as(hp&os&fs&ws0&Ptr&_&Max&_&Tx&Fm&Mf&Fh&_).
refine(Y06 input ctxt initial k y z ev hp v watch D M0 Visit Fr Ex Ptr Max ltac:(lia)_ Call).
refine(Ygsg s y ev rec l watch Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap;left;destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.
Theorem Yii0 input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low.
exact(Yihz input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl(or_introl Low)).
Qed.
End Qcbl.
Module Qcbm.
Import Qae QcXA QcaT QcZi Qjg Qk9 QcZk QcF Qcu QbO2 Qcp QsJ QHa QbYR QbAE Qew Qag QbW Qao.
Import asm.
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
Import Qjr QbYT Qat QZ QT QU Qcq Qaa QaE QQ QbF Qac Qaq QJ QmG Qls QN Qau SiteTracker Qad.
Import QcVJ QfL QaC QjQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(cell dir:word 64)(floor:N)(packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun u:state 64 F=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u.
Let Reads:=Yfv dir(w2n arr+128)(w2n tx)X(F:=F).
Lemma Yii1(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v: (forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) -> (forall p len,X p len ->owns p len) ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->G x ->Reads x ->Ya6 x ev rec ->Step z/\G z/\Reads z/\Ya6 z ev rec.
Proof.
intros Sub Incl M B At Here En Run Old Reg Rx Stack.
destruct(Yig9 o bs pl rows n bo arr tx log buf msg fence first kb ws X Before After h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run Old)as(Post&Keep).
split;[exact Post|].
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygr o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(Yiew bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(now rewrite Bytes)BsO TxO FenceO(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj(proj1 Reg)(conj(proj2 Reg)(YP9 x dir _ _ X owns Incl Rx)))))as(Rz&Lz&_).
split;[exact(conj Rz Lz)|].
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)X y z Mx(Yow _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+intros q H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yf65(Yh guestFn_warm_address)y z hp(Some(panSem.Return v))ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top&Pt&_&Grow&_).
exists top;auto.
+refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros p len O _ _ q Cell;exact(Keep p len q O Cell).
- refine(Yfwb y z ev rec scratchStart Fr Pf _(QHa.warm_address_above y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run) (YiC x y ev rec eq_refl Stack)).
intros k In.
destruct(YgPp y z ev a _ v Fr Mx Act S168 Key Run)as[Same|(entry&fin&ret&Start&End&T&K&V&SetCall)].
+now rewrite(f_equal(@globals 64 _)Same:globals z=globals y).
+rewrite(f_equal(@globals 64 _)End:globals z=globals fin).
assert(C:code entry=Yi)by exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx)).
rewrite(YYd entry fin _ C SetCall k In).
now rewrite(f_equal(@globals 64 _)Start:globals entry=globals y).
Qed.
End Warm.
End Qcbm.
Module Qcbn.
Import QbF Qcbi QbO2.
Import Qcac QcXA Qk9 Qcr Qew Qag QbW Qae QdU QFk Qan QaF Qao QSf QFv Qgy QfJ QQ QbO Qac QyU QT5 Q0p Qai QJ QTt QY QN Qar Q15 QG QcZu QcZv Q1G Qx1 QaC QbS Qat QcF Qcu Qd2 QcZk QlO Qay QeY Qcp Qdw Qab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QgW Qbi2 QdU Qb3 Qih Qat QT QU Qan QaF QaE Qgy QQ Qa9 Qac Qai Qaq QJ Qb0 Qab QmG QnN QY QN SiteTracker QG.
Import QcVI QfL.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yii2 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcD bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in YgM start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->C x ->G x ->R x ->Ya6 x ev rec ->C z/\G z/\R z/\Ya6 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound G R(out&Init&Origin)Nib Sp Pl Bounds GapKey Room Cover Old Reg Covered Stack.
destruct(history_destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old)as(Post&Keep).
split;[exact Post|].
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YgnC input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
pose proof Bounds as(_&JB&BA&AT&AF).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
assert(O:YgM start(Yh guestFn_get_account)y)by(exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Path))).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
assert(K:Ycv bs tx msg fence first y key).
{ destruct Key as[Sep|New];[now left|right]. exact(Ycf x y _ _ _ _ _ _(Ya3 x y _ _ _ _ _ eq_refl)New). }
split.
- destruct K as[Sep|Created].
+refine(YifE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A _(proj1 Gy)(proj2 Gy)).
intros call dst Rc Lc Slot.
exact(YifG call bs pl rows n bo arr tx log builder msg fence first dst key(Yet call bs tx msg fence first _ owns Rc(fun p len H=>Cover p len(or_introl H)))Lc GapKey Slot Sep).
+exact(YifI input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A Created(proj1 Gy)(proj2 Gy)).
- split.
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_get_account)y z(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*intros base len Own High _ watch Cell;apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto].
+destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Stack as(_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_&_&_&Top).
pose proof(proj1 I)as Live.
pose proof(proj2(proj2 I))as Reads.
pose proof(Yw7 bs tx msg fence first y key K Reads)as Query.
assert(Phase:YHl true y tx key).
{ destruct Query as[[L|H]|[R0 _]].
- left;right;exact(Yi3Y y bs pl rows n bo arr tx log builder msg fence first key Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R0. }
refine(Yfwb y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YiC x y ev rec eq_refl Stack)).
*intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exact(YtR y z _(proj1 Mx)Run _(or_introl eq_refl)).
-- exact(YtR y z _(proj1 Mx)Run _(or_intror(or_introl eq_refl))).
-- exact(YtR y z _(proj1 Mx)Run _(or_intror(or_intror(or_introl eq_refl)))).
-- exact(YtR y z _(proj1 Mx)Run _(or_intror(or_intror(or_intror eq_refl)))).
-- pose proof(YMm y z sp v Mx Ptr Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Ptr].
*intros q Big;exact(YJZ input ctxt s0 k y z v q sp lower bs pl rows n bo arr tx log builder msg fence first D Visit Live key Phase A Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)Big)U P Run Bound).
Qed.
End Qcbn.
Module Qcbo.
Import QbF Qcbi QbO2.
Import Qcac QcXA Qk9 Qcr Qew Qag QbW Qae QdU QFk Qan QaF Qao QFv QfJ QQ QbO Qac QyU Q0p Qai QJ Qaj QTt QY QN Qar Q15 QG Qx1 QaC QbS Qat QcF Qcu Qd2 QcZk QlO Qay Qcp Qdw Qab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbi2 QdU Qb3 Qih Qat QT QU Qan QaF QaE QQ Qa9 Qac Qai Qaq QJ Qb0 Qab QmG QnN QY QN SiteTracker QG.
Import QcVI QfL.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qjr QA3 QIh QdU Qb3 Qih QeB Qat QT Qag QU Qan QaF Qa8 QaE QQ Qa9 Qac Qai QJ Qb0 Qab Qaq Qaj QmG QFC QHx QY QN Qdm SiteTracker QG Qay.
Import QEF QcaO QfL Qar Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Qcbh QcaN Qbi9 QbYK QcIB Qau.
Theorem Yii3 input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->YbC s log ->Ya6 s ev rec ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in YgM boot main s ->Ybc boot pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya6 x ev rec ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya6 z ev rec.
Proof.
intros D boot main builder Work Sys U P Before After M Fetch B Loc Order Floor Time Init(Journal&Cap)AtStart G R(out&Out&Origin)Nib Sp Pl Bounds GapKey Room Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
pose proof Bounds as(_&JB&BA&AT&AF).
assert(Words:forall base len watch,X base len ->YA base len watch ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros base len watch O C Above End.
exact(Yihv input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work O C ltac:(lia)ltac:(destruct C;lia)Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split.
{ destruct Covered as(hp&parts&records&zones&index&H&Seed&Read).
destruct(Read(Yq index)88(or_intror(or_introl(conj eq_refl eq_refl))))as(O&Lo&Hi).
exact(proj1(Words _ _(Yq index)O ltac:(unfold YA;lia)Lo Hi)). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
assert(Cx:FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbN))).
{ assert(Keep:keeps_key(strlit "journal_cap")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj2 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal_cap"))Eq)Cap). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Seg.
pose proof(reached_trans _ _ _ _ _ _ Sys Seg)as Visit.
pose proof(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)as Sy.
split.
{ pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
exact(Yig4 input ctxt initial k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key(ev+n2w 240)%w D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Seg)))Visit Room Cover eq_refl eq_refl Sy RR(conj Jx Cx)Bounds GapKey(proj1 Gy)Call Bound(proj2 Gy)). }
split.
+destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_move_ether)y z(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Call)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
*intros base len Own High End watch Cell;exact(proj2(Words base len watch Own Cell High End)).
+destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Stack as(_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_).
pose proof AtStart as(_&_&_&b0&ht0&cap0&fp0&sp0&_&_&_&_&_&_&_&P0&F0&_&Le&Top).
destruct(YgnQ input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w D U P Visit Call Bound(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl Sy RR)as(_&_&_&_&High).
refine(Yfwb y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YiC x y ev rec eq_refl Stack)).
*intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply(Yhqe y z _(proj1 Mx)Call);cbn[Yhqc List.map List.In];tauto).
transitivity(Some(ValWord sp));[exact(Yhqb y z sp v Mx Ptr Call)|symmetry;exact Ptr].
*intros q Big;pose proof(N.le_trans _ _ _(proj1 Fr)Big)as Hi.
refine(High q Hi(YgPU input ctxt initial k h q lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi _ move y z _ Into Call Bound)).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exists fp0,sp0;repeat split;try assumption;lia.
Qed.
End Qcbo.
Module Qcbp.
Import QbW Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qey QQ Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qa7 QaT.
Import QcXC Qk9 QcSH Qaz5 QcF Qcu QbOW QcXD QcXA.
Theorem Yii4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm sel:mapped s ->YHg s bs tx msg fence first hp old fresh warm owns ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yaw s ->Yfv dir(w2n arr+128) (w2n tx)sel s ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) -> (forall a,w2n a+8<=w2n tx ->memory t a=memory s a) ->YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw t/\Yfv dir(w2n arr+128) (w2n tx)sel t.
Proof.
intros M Layout(_&Cat)Links C0 End Al Grow Keys Dom Byte Keep Low.
pose proof C0 as(h&parts&records&zones&ix&Ptr&Frozen&Span).
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+refine(YiYj s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
+refine(YiYi s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;apply Low;pose proof(Span b len P)as(_&_&Hi).
unfold YA in C;lia.
- split;[exact(YiM7 s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links)|].
refine(YN2 dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+intros h0 P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;exists top;exact(conj End(proj1 Grow)).
+cbn;tauto.
+cbn;tauto.
+intros base len Own High Hi watch Cell;apply Low;unfold YA in Cell;lia.
Qed.
End Qcbp.
Module Qcbq.
Import Qcbp QbW Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QaE Qiq Qey QQ Qac Qab QJ QN.
Open Scope N_scope.
Import Qa7 QaQ QaT.
Import Qk9 QcF Qcu QbOW.
Import QcZk Qcbl QbZi QbYH Qcp QbO2 Qbkl QbXE QblA Qat QZ QT Qag Qa2 Qao QfI QaG QaE Qey QQ Qac QJ QN QG Qzw QbW Qt4.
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
Import Qjr QBG QbZ3 Qbl7 QbYL QbiB QdU Qb3 QJN Qih Qat QZ QT Qag Qcl Qan Qnn QaF QfI QaG Qah QaE QQ Qa9 QbF Qac Qai QJ QmG QFC QY QN Qdm Qau SiteTracker QG.
Import QcVM QfL Qab Qaq QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yii5 input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya6 x ev rec ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya6 z ev rec.
Proof.
intros D boot main builder Res R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G R Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros watch End;exact(Yii0 input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKY input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygsf input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Ycc s y bs tx msg fence first).
{ intros X0 RT;exact(Ya3 x y _ _ _ _ _ eq_refl X0(proj1(Rel X0 RT))). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as((Runtime&Cat) &Links).
destruct Runtime as(hp&old&fresh&warm&Layout).
pose proof Layout as(H&Align&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wm&Gr&ND&Bounds).
assert(Lay:YgV y bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(conj H(conj Align(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wm _))))))))))))).
split;[split;[|exact(proj2 Gr)]|split;[exact ND|intros p len O;exact(Bounds p len(Cover p len O))]].
intros r I;destruct(proj1 Gr r I)as(Ready&Apart).
exact(conj Ready(fun b1 len p bytes O=>Apart b1 len p bytes(Cover b1 len O))). }
destruct(YgMP y z _ hp v(or_introl eq_refl)Mx H Align Lim Call)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals z)key=FLOOKUP(globals y)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?key=_=>exact(YbP _ _(YbL key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end. }
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory z a=memory y a).
{ intros a0 Cell;exact(Ygsj input ctxt initial k s y z ev rec l hp v a0 bs pl rows n bo arr tx log builder msg fence first old fresh warm D M0 Visit Fr Ev Ex Packet Slot Header After Res Pre Lay(or_introl Cell)Call). }
destruct(Yii4 y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp top old fresh warm X Mx Layout(proj1(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg))Links(Yow dir(w2n arr+128) (w2n tx)X x y eq_refl Covered)Pt Al Span Keys Dom Byte Keep(fun p H0=>proj2(Words p H0)))as(Gz&Lz&Rz).
split;[exact(conj Gz Lz)|split;[exact Rz|]].
- refine(Yfwb y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YiC x y ev rec eq_refl Stack)).
+intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with|- FLOOKUP _ ?key=_=>exact(YbP _ _(YbL key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end.
+intros a0 Above;exact(YgPN input ctxt initial k y z ev hp v a0 D M0 Visit Fr Ex H Lim(or_intror(N.le_trans _ _ _(proj1 Fr)Above)) (YgSs s x ev rec a0 Packet Fr Header Above)Call).
Qed.
End Qcbq.
Module Qcbr.
Import QbW.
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
Import QbYB Qb3 QH4 Qci QZ QT QU QbAT QDs QD2 QvH Qaa Qao QbDV QQ QJ QeK QN QCC Qjc SiteTracker Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbiK Qcbp Qcp QbO2 Qk9 QcF Qcu Qa2.
Import ListNotations.
Theorem Yii6 {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret pl rows n bo arr log buf cell dir floor owns packet bytes sel:Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Yj s ev 136=Word tab ->YsN tab ok on oo ev stride oc ->YnC s tab ok on oo oc size stride ->w2n rec+104<=w2n oo ->QbYB.covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall a,YSc s tab a ->memory x a=memory s a) ->mapped x ->YgD x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->Ycc s x bs tx msg fence first -> (forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u in let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=F)in YH ev ->G x ->Read x ->Ya6 x ev rec ->G t/\Read t/\Ya6 t ev rec.
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Yde x h z P Z)as Id;subst z.
assert(Rx:YnC x tab ok on oo oc size stride).
{ apply(YWn s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Yde s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YHv(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y0r x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
intros Pre Low G Read Fr((Tables&Cat) &Links)C0 Stack.
pose proof Tables as(h0&old&fresh&warm&Layout).
pose proof(Yde x h h0 P(proj1 Layout))as Eq0;subst h0.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Keys:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)nm=FLOOKUP(globals x)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?name=_=>exact(YbP _ _(YbL name 10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end. }
assert(Post:YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw t/\Read t).
{ refine(Yii4 x t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes h top old fresh warm sel M Layout(conj Tables Cat)Links C0 Pt Al(conj More Cap)Keys D Byte _ Low).
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&W&Gr&_).
intros a A0.
assert(Fz:YfOL x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfOM x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(Yf75 x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yo by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(Ygnn s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a Res H Pub Order R(N.le_trans _ _ _ Bound Max)Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
}
destruct Post as(Reg&L&New).
split;[exact(conj Reg L)|split;[exact New|]].
refine(Yfwb x t ev rec(w2n ev)Fr(N.le_refl _)_ _ Stack).
- intros nm[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with|- FLOOKUP _ ?name=_=>exact(YbP _ _(YbL name 10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end.
- intros p Big;refine(Yf5T x t tab ok on oo key p oc size stride value ret Rx M T K V Run(N.le_trans _ _ _(proj1 Fr)Big)_).
destruct Order as(Floor&O&N&Kt&Tab);unfold YGh,YtY;lia.
Qed.
End Qcbr.
Module Qcbs.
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
Import QbYB QbZ7 QBG Qb3 QbiJ Qex Qci QZ QT QGI QD2 Qcl QvH Qao QfI QaG QAJ QQ Qjs Qac Qbn Qaq QJ QeK QN SiteTracker Qc2 QiN Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcbr Qcp Qk9 QcF Qcu QcZk Qcbk.
Import Qjr QbZ4 QBG QbZ3 Qbl7 QbYL QbiB QbiD QdU Qb3 QJN QbiJ Qih Qat QZ QT Qag Qcl Qan Qnn QaF QfI QaG Qah QcLA QaE QQ Qa9 QbF Qac Qai QJ QcVH QFC QY QnA QN Qdm Qau SiteTracker QG.
Import Qcbj QfL QbiK QmG Qab Qaq QaQ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yii7(s h x t:S)ev rec tail bs tx msg fence first hp site args body ls rt ret pl rows n bo arr log buf cell dir floor owns packet(stop:word 64)sel:mapped h ->YE h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcC s ev rec ->QbYB.covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yj s ev 136=Word tab ->forall a,YyM s tab ev a ->memory x a=memory s a) ->YgD x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Ycc s x bs tx msg fence first -> (forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in G x ->Read x ->Ya6 x ev rec ->G t/\Read t/\Ya6 t ev rec.
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2p _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf0 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qex.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgT 136)=Some(ValWord d))in Arg.
rewrite(Ye1 x ev 136 tab Eu(Ycm x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YG3 s x y tx msg Step(YN3 x y tx msg eq_refl eq_refl eq_refl))as Sy.
intros Pre Low G Read Reg Covered Stack.
exact(Yii6 s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret pl rows n bo arr log buf cell dir floor owns packet(w2n stop-w2n packet)sel Res H Msg Tx Pub Order R BoundRec Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run(Yfa s x y _ _ _ _ _ Pre(Ya3 x y _ _ _ _ _ eq_refl))Low Fr(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg) (Yow dir(w2n arr+128) (w2n tx)sel x y eq_refl Covered)(YiC x y ev rec eq_refl Stack)).
Qed.
Theorem Yii8 input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya6 x ev rec ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya6 z ev rec.
Proof.
intros D boot main builder Log R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G Read.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros watch End;exact(Yihy input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycc s x bs tx msg fence first).
{ refine(YgRr h x site args(fun u=>Ycc s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre own0 Rtmp.
refine(Yjg u w bs tx msg fence first own0(Pre own0 Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path own0 Rtmp.
exact(proj1(Ygsf input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path own0 Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKY input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygnm input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfa s u y _ _ _ _ _ Pre(Ya3 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi2s input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y12 input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
exact(Yii7 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v pl rows n bo arr log buf cell dir floor owns packet stop X Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call Prev(fun p H0=>proj2(Words p H0))Reg Covered Stack).
Qed.
End Qcbs.
Module Qcbt.
Import QBG QgP Qab QaH Qaa QZ QaM QbUw QbVQ QbVP Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QPE QbUu QbUv Qih QT Qcl Qao Qcd QaU Qbm QAJ QpX QQ QbO Qac QdH Qaj Qaq QJ QfU QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yii9 {F}(h x z:state 64 F)ev rec q r:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YN6 q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaZ r ->Ya6 x ev rec ->Ya6 z ev rec.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymo(fun _=>false)q=true).
{ destruct q;cbn[Yp5]in Check;try discriminate Check;cbn[Qaj.Ymo Qab.Ymo];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygj _ NoCalls q Read x z r(Yda _ _ _ _ C At)Run)as Eq.
exact(YiC x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Ywc _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(YgIu x z ev rec(proj2(Ybl _ _ _ _ Run))_ Live).
intros j J;unfold QZ.Yj.
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiiA {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlP x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YN7 ->lreach opcode h site x ->YN site f args ->P x ->Ya6 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z/\Ya6 z ev rec) ->P h ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t/\Ya6 t ev rec.
Proof.
intros M Ev Fr Move Write Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi L))Ev). }
refine(YET opcode h(fun u=>P u/\Ya6 u ev rec)YN6 YCg M _ _ _ destruct_checked r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px&Sx);split;[|exact(YiC x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px&Sx)Body Flow.
split;[|exact(Yii9 h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ L)) (YgPJ h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px&Sx)En Body Flow.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCg in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact(YiC x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+split;[|exact(YgIv x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(Y2v x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply bool_decide_spec in Mask;subst f.
split;[exact(Move x z Mx(YWm x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px)|].
destruct(YcN x z(strlit "to_address_masked")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Look:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Look)as ->.
pose proof Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx) (Active site x L)ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G&W).
refine(YgIu x z ev rec G _ Sx).
intros j J;unfold QZ.Yj;apply W;left;cbn[List.In]in J.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgPK f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qcbt.
Module Qcbu.
Import Qcbt QBG Qcp QaC QcZl.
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
Import QbUY QbUb QbUw Qat QT Qao QaE QaU QQ Qaq QJ QfL Qud QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QrL QlO QcZm QcZk QcXA Qk9 Qat QcF Qcu QbS Qae Qab.
Import QPE.
Theorem YiiB(h t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in let I:=fun x=>Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G x/\Read x in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->mapped h ->YH ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall site f args x body ls rt v z,List.In f YN7 ->lreach opcode h site x ->YN site f args ->I x ->Ya6 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z/\Ya6 z ev rec) ->I h ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t/\Ya6 t ev rec.
Proof.
intros builder G Read I Sub Room M Fr Before After Writers Init Stack Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0K bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YN2 dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->YlP x y ->I x ->I y).
{ intros x y Mx Op(Pre&Rx&C).
pose proof Op as(Gl&D&B&W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry&Cy).
exact(conj(YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
exact(YiiA h t ev rec I r lower M(proj1 Stack)Fr Move Writers Init Stack Run Good Time).
Qed.
End Qcbu.
Module Qcbv.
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
Import Qjr QBG QbZ3 Qbl7 QbYL QbiB QdU QJN Qat QT Qan Qnn QaF QaE QQ Qa9 QbF Qac Qai QJ QmG QFC QN Qdm Qau SiteTracker QG.
Import QcVM QfL Qab QaQ Qcbg Qcbh QcaT Qcac Qcbi Qcbk Qcbl Qb0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Qcbm Qcad Qcbn Qcbo Qcbq Qcbs Qcbu Qx1 Qd2 Qdw Qk9 QcF Qcu QbS QaC QbF Qcp QaU Qay QBG.
Theorem YiiC input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->YbC s log ->Ya6 s ev rec ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in YgM boot main s ->Ybc boot pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,X p len ->owns p len) ->Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) ->forall h t r,reached main s opcode h ->Yl h=Yl s ->Yjh h bs pl rows n bo arr tx log buf msg fence first ws kb X ->G h ->R h ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->G t/\Ya6 t ev rec.
Proof.
intros D boot main builder Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start G R Out Nib Sp Pl Bounds Gap Room Sub Incl Res R0 Pack.
intros h t r Hit Eq Seed Gh Rh Sh Run Good Cut.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
assert(Base:forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len)by(intros p len O;exact(Sub p len(or_introl O))).
refine((fun result=>conj(proj1(proj2(proj1 result)))(proj2 result)) (YiiB h t ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns X Sub Room Mh Fr Before After _(conj Seed(conj Gh Rh))Sh Run Good Cut)).
intros site f args x body ls rt v z Name At Here(Old&Reg&Covered)Stack En Call Bound.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(Yii1 s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After cell dir floor packet(w2n stop-w2n packet)owns h x z root stack ev rec tail l a b site args body ls rt v Base Incl Mh Bh At Here En Call Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YigH input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yii2 input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yii3 input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start Out Nib Sp Pl Bounds Gap Room Sub h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yii5 input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)Base h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yii8 input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
Qed.
End Qcbv.
Module Qcbw.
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
Import QcC Qjn Qfk QeY QFh Qat QDz Qvk Qnn QYA Qo5 Qgz QwJ QeK QaQ Qar Qau QfL Ql6 Q70.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiiD(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,YZ s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcK s p b len ->owns b len/\w2n msg+176<=w2n b) ->YZ s bs tx msg fence first sel ->Yf2 sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (b=msg/\len=176))) ->Ycx s bs tx msg fence first frames ->w2n bs<=w2n log ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/Yoa s frames b len).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart) (owns&Own&Full)RT Clean Ends Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(sel b len \/Yoa s frames b len) \/Yop ws item b len).
assert(Clear:forall q,List.In q inner ->Yau X q).
{ intros q I.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[[Selected|W]|Curr].
{ destruct(Ends b len Selected)as[Old|[-> ->]].
2:{ pose proof(proj2(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
pose proof Lay as(_&_&_&_&_&Fm&Size&_).
unfold YU in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YJa s hp q d size Rq Seg));lia. }
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Ylq s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YJa s hp q d size Rq Seg));lia. }
assert(Base:YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(Yrg s bs tx msg fence first sel(Yoa s frames)RT _).
refine(Yet s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len[Selected|(p&r&I&Rel)]c k Seg.
{ exact(Clean ws item Cache b len Selected c k Seg). }
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.
Theorem YiiE(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,YZ s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcK s p b len ->owns b len/\w2n msg+176<=w2n b) ->YZ s bs tx msg fence first sel ->Yf2 sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->Ycx s bs tx msg fence first frames ->w2n bs<=w2n log ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/Yoa s frames b len).
Proof.
intros builder Head Own RT Clean Ends.
exact(YiiD s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head Own RT Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcbw.
Module Qcbx.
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
Import Qjr QBG QbZ3 Qbl7 QbYL QbiB QdU QJN Qat QT Qan Qnn QaF QaE QQ Qa9 QbF Qac Qai QJ QmG QFC QN Qar Qdm Qau SiteTracker QG.
Import QcVM QfL Qab QaQ Qcbg Qcbh QcaT Qcac Qcbi Qcbk Qcbl Qb0 QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws(X:word 64->N->Prop)base len(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first X -> (forall p len,YcK s ev p len ->X p len) -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yiht s watch(fun q=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X)main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here(Old&Word)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:QyJ.tracked X bs watch)by(split;[unfold YA in Cell;lia|exists base,len;auto]).
change(Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory s watch).
rewrite<-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(Yig9 s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Cache Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Yihz input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Yihx input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Qcbx.
Module Qcby.
Import QcJk QcJl QcJj QaF QbTz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbNA QbIJ QbN9 QbIc QbIG QbId QT Qhq QQ Qac Qai Qcj Qj6 Q6B Qaq QJ QaW Qb0 QFz QY QN SiteTracker QG Qar6 QbID Qae QGo Qas Qad Qcx.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Theorem YiiF input ctxt s0 k sys s h lower ws item x z v sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->Yn s h ->w2n h<=w2n Yy ->YbY s h ws item ->lower<=clock(snd(evaluate(Ycs,s))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->reached Ycs s YKh x ->Ymz sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(YKh,x)=(Some(panSem.Return v),z) ->YvD x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaP _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(YffU x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Yaa _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaP _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdOf site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(Yld YdOf start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
- assert(Trie:YfuK x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qj6.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Yhy9 input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp&Heap&Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:Y7 e).
{ refine(Yld Yfex start e YwA lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yn e h0)by exact(proj1 Pt).
unfold Yn in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(Yffn e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(Yfge input ctxt s0 k x floor D RootX High(YhyE input ctxt s0 k sys x z sp lower v bs floor D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+intros a A;exact(YhyF input ctxt s0 k sys x u bs inputs body local sh rv D M Sys Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIG QbCE QT FirstDirectRows Qhq QQ Qac Qai QdH Qj6 Q6B QJ Qb0 Qaj Qdu QFz QY QN SiteTracker QG Qae QGo Qad Qcx.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Import HostMemory.
Import ListNotations.
Theorem YiiG input ctxt s0 k sys s h lower ws item t ret sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->Yn s h ->w2n h<=w2n Yy ->YbY s h ws item ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Ymz sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YvD s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>YvD s x floor).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YfHN Ycs s P Same YgGk _ Ms(proj1 YgGl)_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(Yda _ _ _ _(proj1 Ms)L)as C.
rewrite<-(H a High).
unfold YgGk in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcN x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YKh,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(YffP s x Ycs sp site Ms Ptr(proj2 YgGl)L)as K.
exact(YiiF input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(Qj6.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.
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
Import QFe Qjn Qyx QbTF QbU0 Qzw QbhK QbhL Qt4 QbO2 QbTx QbTz Qat QT QU FirstDirectRows Qao QQ Qac Qai Qcp Q6B Qgq QJ QaW Qb0 Qab QFz QY QaL QN Qau QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YiiH input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycs before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya6 mark ev rec ->mapped mark ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->YbQ mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yg6 mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yl before=Yl marked ->evaluate(Ycs,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->Ya6 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YgGh mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(Yra marked before ev rec Next Live)as Sb.
pose proof Sb as(_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
pose proof(Y4b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
refine(Yfwb before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(YgGi before done_ top v(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YiiG input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.
Theorem YiiI input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya6 c ev rec ->Yam c bs pl rows n bo arr tx log builder msg fence first ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya6 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y1O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yra c t ev rec Frame Live).
- apply(Yra done_ t ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YiiH input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yra c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yii c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yhd c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End Qcby.
Module Qcbz.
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
Import QbNu QFe Qjn QbNQ QbNI QbNP Qzw QbhK Qt4 QbO2 QbFN QbFO QbFM Qat QZ QT QEa QU Qbc Qd8 FirstDirectRows QvH Qww Qao Qhq QsJ QQ Qa9 Qac Qcp QJ Qab QjQ QN Qau SiteTracker Qay Qbx QHD Qaz QanG Qad.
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
Import QbNu QFe Qjn QbZo QbZp QbFO QbZq Qr2 QbFM QZ QT QEa QU Qbc Qd8 FirstDirectRows Qww Qaa Qhq QQ Qa9 Qab QaL QN SiteTracker Qay Qbx QHD QaT QdS Qa0 Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiiJ {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->Yb6 c tx ->Ygg c tx ->YbQ c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yg6 c bs addr ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfU c YCw mid/\ evaluate(YCw,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\ (forall ev rec,YH ev ->Ya6 c ev rec ->Ya6 mid ev rec) /\ Ya mid(strlit "addr")addr/\Yg6 mid bs addr/\ YbQ mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yam mid bs pl rows n bo arr tx log builder msg fence first/\ Yj mid msg 32=Yj c msg 32/\Ygg mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[YfU Yh guestFn_get_storage body]in Run.
destruct(Yxj YfU c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YB3)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Site))as Mx.
destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Mark))). }
pose proof(YeVR c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yfwb c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qww.YeWU)as ->.
exact(eq_trans(YYd(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I) (f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfYC x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhd z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YglR c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yii c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(YglT x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs)Rx(Yii z1 x1 bs addr eq_refl Kz)Mx(YaT _ _ _)Mark)|].
pose proof(YgT1 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:Yb6 x1 tx).
{ apply(Yh7 c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp&_&_&_&_&_&_&_&TF&FM&Top&Fit0&_).
unfold Yj;apply U1;right;rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y4W c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YgT2 x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark)|].
destruct(YgT3 x1 mid bs pl rows n bo arr tx log builder msg fence first(YD bs)Rx Fx Lx(proj2 Order)Mx(YaT _ _ _)Mark)as(Rm&Same&Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End Qcbz.
Module Qcc0.
Import FirstDirectRows.
Import QaT Qcby Qcbz QaF Qcu QbhK QaL.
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
Import Qzw Qt4 QbFO QbO6 Qat QT QU QQ Qa9 Qac Qgq QJ Qab QN SiteTracker Qay Qbx.
Import Qjn QFe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbU0 QbNP Qao Qcp QY QG Qb0 Qai Qad QaW.
Theorem YiiK input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YfU c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya6 c ev rec ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->YbQ c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yg6 c bs addr ->Yaw c ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya6 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack Addr Sk Order Cache Key Links Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yam c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(Links bs tx B T)as(Fields&Rows&_).
destruct(YiiJ c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb M Addr Sk Order RM Fields(conj(Rows(Build_record_table 24 52 56 32)ltac:(cbn;tauto)) (Rows(Build_record_table 56 20 24 8)ltac:(cbn;tauto)))Cache Key Run)as(mid&last&L&End&Close&StackMid&A&Km&Cm&Rm&_).
apply(Yra last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(YfxV YfU c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yra mid last ev rec Frame Live).
- apply(Yra done_ last ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YiiH input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws cache kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yra mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) (Yhd mid mark _ _ _ _ _ _ _ _ _ _ _ _ Rm(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)) (YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yii mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End Qcc0.
Module Qcc1.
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
Import QgW QbaI Qb3 Qc8c QZ QU Qvk QaE QQ Qcv QcJw QaQ Qar Qau QaxJ QaT QbA Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeIM,s)=(Some(panSem.Return ret),t) ->YZ s bs tx msg fence first X -> (forall q,List.In q items ->Yau X q) ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YA base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(Yhyp s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhYM en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya3 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update base len watch Own _ Cell).
2:{ right;exact High. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgTf en bs tx msg fence first hp outer target(Ycf s en bs tx msg fence first target(Ya3 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya3 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yav outer=20).
{ destruct(Ybo _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qcc1.
Module Qcc2.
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
Import QgW QbUS Qb3 QbcQ QFt QbU1 Qat QT QU FirstDirectRows Qan Qvk QaF Qah QaE QQ QbO Qt5 Qod Qb9l Qac Qai QJ Qeq QnN QY QaQ QN Qar Qau QG QaT Qad.
Import QbVI Qcab Qcc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbK s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YA base len watch ->memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Yhd s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>YbK x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcW s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\Yfm account bs target \/Yfr account tx 8 20 target/\Yfr account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(YlT account bs tx msg fence first target(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Created) (YdY s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlT account bs tx msg fence first target Ca(YdY s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgYN input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Ycf after en bs tx msg fence first target(Ya3 after en bs tx msg fence first Frame)).
exact(Ycf account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgHX input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya3 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcW after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto]. }
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s), <-Stable,<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret X Me(YC7 en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Pos Tail(Ya3 after en _ _ _ _ _ Frame X RaX)Away base len watch Own High Cell).
Qed.
End Qcc2.
Module Qcc3.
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
Import QjC QbZG QgW QbZn Qb3 Qba2 Qih Qat QZ QT Qan QaF Qao Qni Qgy QQ Qt5 Qod Qai Qaq QJ Qb0 Qeq QcKj QcKX QfL Qud QY QN SiteTracker QG Qad.
Import Qcc2 QaE Qar Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YA base len watch ->memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time Bundle.
destruct(YSO h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(YAh x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdY x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi15 x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) (Ya3 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Yci s bs tx msg fence first target)in Query.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qgy.Yec s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygl s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys D Sys(reached_trans _ _ _ _ _ _ Path Visit)U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size(or_introl R)).
Qed.
End Qcc3.
Module Qcc4.
Import Qae Qcu Qcc3 QcXA Qk9 QcV8 Qdw QcF QaC QeY Qcr Qew Qag Qac QbW.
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
Import QgW QbZn Qba2 Qat QZ QT Qan QaF Qao QQ Qai Qaq QJ Qb0 QcKj QcKX QfL QN SiteTracker QG.
Import QaE Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiiL input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall a len,YS bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->YbV bs tx log bo arr floor ->G x ->R x ->G z ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle G R Sub Bounds Rx Reads Rz.
split.
{ exact(proj1(YiTc input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time(Yet z bs tx msg fence first _ owns(proj1(proj1 Rz))Sub)Bundle)). }
split;[exact Rz|].
pose proof(history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle)as Hold.
destruct(YSO h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(path_mapped _ _ _ _ Map(Yaa _ _ _ _ At))as Mx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr0&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)X x z Mx Reads _ Dom Byte _ _ _).
- intros h0 H;unfold Yn in H,Ptr0;rewrite Ptr0 in H;injection H as<-.
destruct(YhV(Yh guestFn_set_storage)s z(w2n hp)v(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr0(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(Yh guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- intros b len O Lo _ a WordAt;destruct Bounds as(_&JB&BA&_);exact(Hold b len a O ltac:(lia)WordAt).
Qed.
End Qcc4.
Module Qcc5.
Import Qba9 QbaI QbU0 QbUV Qbhm QcJw Qcp Qao.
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
Import QgW QbUS QYy Qb3 QbcQ QFt QbU1 Qat QT QU FirstDirectRows Qan Qvk QaF Qah QaE QQ QbO Qt5 Qod Qb9l Qac Qai QJ Qeq QnN QY QaQ QN Qar Qau QG QaT Qcu Qad.
Import QbVI Qcab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Import QcZz QcXA Qk9 QcZk Qdw QcF QaC QbS Qcr Qew Qag QbW Qae Qni QaxJ Qx1 Qd2 Qay.
Theorem YiiM input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first prior address items target kb ret X sys cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let C:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbK s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (YcL bs target \/Yci s bs tx msg fence first target) ->YgM start body s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->G s ->C s -> (forall en fin,mapped en ->G en ->C en ->YbK en bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->Ya en(strlit "addr")target ->Ya en(strlit "key")kb ->Ya en(strlit "outer")address -> (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeIM,en)=(Some(panSem.Return ret),fin) ->G fin) ->G t/\ (forall ev rec,YH ev ->Ya6 s ev rec ->YFU s ->Ya6 t ev rec).
Proof.
intros builder G C D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time Query(out&Init&Origin)Nib Sp Pl Bounds Gap Space Sub Gs Cs Update.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Yhd s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>YbK x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcW s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\Yfm account bs target \/Yfr account tx 8 20 target/\Yfr account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(YlT account bs tx msg fence first target(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Created) (YdY s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlT account bs tx msg fence first target Ca(YdY s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgYN input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Ycf after en bs tx msg fence first target(Ya3 after en bs tx msg fence first Frame)).
exact(Ycf account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgHX input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya3 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcW after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
pose proof Bounds as(_&JB&BA&_&AF).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s account Entry Gs)as Ga.
assert(Next:G after).
{ refine(YifP input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns account after v target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Origin At))) (QY.reached_trans _ _ _ _ _ _ Visit At)Read ltac:(lia)Space Sub Gap Arg _(proj1 Ga)(proj2 Ga)).
destruct Query as[Sep|Cr];[now left|right].
exact(Ycf s account bs tx msg fence first target(Ya3 s account bs tx msg fence first Entry)Cr). }
assert(Ca:C after).
{ pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(proj1(proj1 Ga))as(hp&os&fs&wm&Ptr&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)X account after Ma(Yow _ _ _ _ s account Entry Cs)_ Dom Byte _ _ _).
- intros h H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YhV(Yh guestFn_get_account_optional)account after(w2n hp)v(proj1 Ma)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Read)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(Yh guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- intros base len Own High _ watch Cell;apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto]. }
split.
2:{ intros ev rec Fr Stack Four.
assert(Live:Ya6 after ev rec).
{ pose proof(Yra s account ev rec Entry Stack)as LiveA.
destruct Mode as[(Phase&_)|(Resident&_)].
- exact(YgHb input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _ Visit At)Ta Phase Arg Fr LiveA U P Read ltac:(lia)).
- exact(Ygmj input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _ Visit At)Ta Resident Arg Fr LiveA U P Read ltac:(lia)). }
destruct(Yhyp en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret Me(YC7 en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Tail)as(u&w&hp&outer&registry&count&Width2&Shift&Mu&Ru&Au&Ku&Tu&Selected&Write&Final).
apply(Yra w t ev rec(eq_trans Exit Final)).
pose proof(Yra after u ev rec(eq_trans Shift Frame)Live)as StackU.
destruct Pos as[Created|Pos].
- exact(proj1(YgTg u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec Mu Ru Selected L(Ycf en u bs tx msg fence first target(Ya3 en u bs tx msg fence first Shift)Created)Au Ku Tu(Width2(Width Four))Fr StackU Write)).
- exact(proj1(YgTR u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec Mu Ru Selected L Pos Au Ku Tu(Width2(Width Four))Fr StackU Write)). }
refine(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns fin t Exit _).
exact(Update en fin Me(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns after en Frame Next) (Yow _ _ _ _ after en Frame Ca) (YC7 en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)Ad K Ox Pos Tail).
Qed.
End Qcc5.
Module Qcc6.
Import Qa8 Qc66.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaC QbUA QbhX QbUN QbUI QU QPg Qvk QaE QaxT QQ Qcv QaL QN Qar Qau QG3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbW QcXC Qk9 QcSH Qaz5 QcF Qcu QbOW QcXD QeY Qey Qat Qew Qag Qdw Qab.
Import panProps.
  Theorem YiiN {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret cell dir floor packet bytes(wide X:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes/\Yaw u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) -> (forall b len,X b len ->wide b len) ->YbV bs tx log bo arr floor ->mapped s ->G s ->Yfv dir(w2n arr+128)(w2n tx)X s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items -> (forall q,List.In q items ->Yau X q) ->YGO s tx prior log kb address(w2n tx)items hp outer registry count ->Ya s(strlit "key")kb ->eval s YEw<>Some(ValWord(n2w 1)) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B&JB&BA&AT&AF)M((Wide&Cat) &Links)Read(pr& (rn&_&_&_&_&_&Owners&Ext&_) &_)Away(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)K Hit Run.
destruct Choice as[Bad|(r&I&W&Pair)];[contradiction|].
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Wide as(top&old&fresh&warm&Full).
change(YHg s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Lay:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_&Ah&L&_&_&_&_&_&_&_&Block&Tx&Warm& (Gr&Sep) &ND&Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A&C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof(QeY.Yet s bs tx msg fence first X wide Wide Incl)as RX.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgmF s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YUp r items).
assert(Group:Ydc s hp owns(r::(rest++active))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YsL _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yq r<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeIi s hp kb r Al Tr Earlier)as Q.
destruct(YgH2 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Align&Grow&HitId&_&_&Gt&Keep&Peers).
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
assert(Cells:forall a,YiD bs tx msg active a ->memory t a=memory s a).
{ intros a[C|[C|[C|(q0&b&len&InQ&Sg&C)]]].
- apply(Keep bs 80 a);[left;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[left;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[left;right;auto|right;lia|unfold YA in*;lia].
- exact(Peers q0 b len a(List.in_or_app _ _ _(or_intror InQ))Sg C). }
assert(Cold:forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[A|[T|[MsgCell|(i&b&n0&Ii&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply List.in_or_app;now left|auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yap(strlit "bs")Ydu _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yap(strlit "ts")YhUm _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
split.
- split.
+exact(YiYj s bs tx msg fence first hp old fresh warm wide Full t stop Pt Align Grow BG TG Dom Byte Cells).
+refine(YiYi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm(w2n tx)parts records zones ix M Cat Full Cold Pt(proj1 Grow)_ _ Dom Byte Frozen _).
*refine(Yap(strlit "bal_accounts")YhK _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*intros b len Pick a C;destruct(Areas b len Pick)as(O&Lo&_);refine(Keep b len a(or_intror O)_ C);right;lia.
- exact(YiM7 s t bs tx msg fence first hp stop old fresh warm wide Full Cold Pt(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End Qcc6.
Module Qcc7.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qbh QaL Qay1 Qau QaT QbA Qa0.
Open Scope N_scope.
Import QJU Qb9O Qa7.
Lemma YiiO {F}(s:state 64 F)tx fresh address tab off:List.Forall2(YaU s tx)tx_rows fresh ->List.NoDup(map Yq fresh) ->Yj s tx 32=Word address ->List.In off[8;24;40;56] ->Yj s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a/\record_offset a=off/\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists 0%nat,(Build_record_table 8 20 24 32) |exists 2%nat,(Build_record_table 24 52 56 32)|exists 4%nat,(Build_record_table 40 52 56 8)|exists 6%nat,(Build_record_table 56 20 24 8)];repeat split;discriminate. }
destruct Row as(i&a&A& <- &Diff).
destruct(YEH _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v&V& (_&Sv) &_).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Lemma YiiP {F}(s:state 64 F)tx old fresh warm address:List.Forall2(YaU s tx)tx_rows fresh ->List.NoDup(map Yq((old++fresh)++warm)) ->Yj s tx 32=Word address -> (forall r,List.In r old ->Yq r<>address) /\ (forall i,List.In i[8;24;40;56] ->Yj s tx i<>Word address).
Proof.
intros Tr Unique Slot.
rewrite List.map_app in Unique;apply YOm in Unique as(U&_).
split.
- intros r I;destruct(Ybo s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(pre&item&post&Eq& (_&V) &_).
cbn[record_offset]in V;rewrite Slot in V;injection V as ->.
exact(Qb9O.nodup_app_apart Yq old fresh r item U I ltac:(rewrite Eq;apply List.in_elt)).
- intros i I V;rewrite List.map_app in U;apply YOm in U as(_&N).
exact(YiiO s tx fresh address address i Tr N Slot I V eq_refl).
Qed.
Lemma YiiQ {F}(t:state 64 F)(hp top:word 64)r q:Ybj t top q ->Yq q=Yq r -> (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->forall b len,YV q b len ->YV r b len \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Id[->|Low]b len Seg;[now left|].
destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
End Qcc7.
Module Qcc8.
Import QPg Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ QaL Qar Qae Qad.
Open Scope N_scope.
Import Qbk QbA Qde Qa0 Qa7 QaT.
Import Qaz5 QcF QbOW QyH QbUN Qau.
Import ListNotations.
Definition YiiR(row q:table_instance):=if decide(Yq q=Yq row)then row else q.
Lemma YiiS(row:table_instance)xs: (forall q,List.In q xs ->Yq q=Yq row ->Yav q=Yav row/\table_stride q=table_stride row) ->List.Forall2 Ycxz xs(List.map(YiiR row)xs).
Proof.
induction xs as[|q xs IH];intros Sizes;cbn;constructor.
- unfold Ycxz,YiiR;destruct(decide _)as[E|E];[exact(conj E(Sizes q(or_introl eq_refl)E))|auto].
- exact(IH(fun r I=>Sizes r(or_intror I))).
Qed.
Lemma YiiT row xs q:List.In q(List.map(YiiR row)xs) -> (q=row/\exists r,List.In r xs/\Yq r=Yq row) \/ (List.In q xs/\Yq q<>Yq row).
Proof.
intros M;apply List.in_map_iff in M as(r& <- &I);unfold YiiR.
destruct(decide _)as[E|E];[left;split;[reflexivity|exists r;auto]|right;auto].
Qed.
Lemma YiiU {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns row:YHg s bs tx msg fence first hp old fresh warm owns ->forall(t:state 64 F)stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a ->memory t a=memory s a) -> (forall q,List.In q((old++fresh)++warm) ->Yq q=Yq row ->Yav q=Yav row/\table_stride q=table_stride row) ->Ydc t stop owns(row::YUp row((old++fresh)++warm)) ->YHg t bs tx msg fence first stop(List.map(YiiR row)old)(List.map(YiiR row)fresh)(List.map(YiiR row)warm)owns.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep Sizes Group.
pose proof(YiiS row old(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as O.
pose proof(YiiS row fresh(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))as T.
pose proof(YiiS row warm(fun q I=>Sizes q(in_or_app _ _ _(or_intror I))))as W.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- refine(Ycy2 t bs _ _ _ _ O). apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+refine(Ycy2 t tx _ _ _ _ T). apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Ycy2 t msg _ _ _ _ W). apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros spec[<-|[<-|[]]];vm_compute;discriminate.
*split.
-- refine(YxE t stop owns _ _ _ Group).
intros q I;rewrite<-!List.map_app in I.
destruct(YiiT _ _ _ I)as[(-> &_)|M];[now left|right;now apply YsL].
-- split;[|intros b len P;specialize(Bounds b len P);lia].
rewrite<-!List.map_app,<-(Ycy3 _ _(YiiS row _ Sizes));exact Unique.
Qed.
End Qcc8.
Module Qcc9.
Import QDN.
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
Import Qcy Qcv Qau QeJ Qar Qfq Qae QaL QaC QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qaa Qiq QQ Qab QJ QaL Qar Qae.
Open Scope N_scope.
Import Qa7 QpU QlK QkZ Qj2 Qaz5 QayF Qks Qeh.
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
Import Qdr QaC QbW Qat Qks QT Qeh Qj2 QQ Qab QcSY QcF QjZ Qar Qau Qae Qa7 QeJ QaL Qcv Qcy.
Import Qfo QkZ.
Open Scope N_scope.
  Import Qcc7 Qcc8 Qb4j Qb4t Qb8e QPg Qa7.
Theorem YiiV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix row:mapped s ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHg s bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YHg t bs tx msg fence first top(List.map(YiiR row)old)(List.map(YiiR row)fresh)(List.map(YiiR row)warm)owns ->Yj s tx 32=Word(Yq row) -> (forall r,List.In r(old++fresh) ->Yq r=Yq row ->row=r \/w2n hp<=w2n(array_keys(table_arrays_at row))) -> (forall a,YA tx 72 a ->memory t a=memory s a) -> (forall r,List.In r(old++fresh) ->Yq r<>Yq row ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s ->Yrw s dir ceiling more others zs ix -> (forall b len,YeE s hp dir more others zs b len \/YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway) (Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Sub Post Slot32 Moves Cells RowWords Stop Grow Accounts Key Dom Byte(m&Alt&AltLimit&Id&Live)Keep.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybj s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
destruct(YiiP s tx old fresh warm(Yq row)Tx ND Slot32)as(NoBlock&NoMark).
pose proof Post as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&_&PostGroup&_).
set(new:=List.map(YiiR row)old++List.map(YiiR row)fresh).
assert(ReadyNew:forall q,List.In q new ->Ybj t top q).
{ intros q I;exact(proj1(proj1 PostGroup q(in_or_app _ _ _(or_introl I)))). }
assert(Pick:forall q,List.In q new ->exists r,List.In r(old++fresh) /\Yq q=Yq r/\ (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))).
{ intros q I;unfold new in I;rewrite<-List.map_app in I.
destruct(YiiT _ _ _ I)as[(-> &r&Ir&IdR)|(Iq&_)].
- exists r;exact(conj Ir(conj(eq_sym IdR)(Moves r Ir IdR))).
- exists q;auto. }
pose proof(proj1 Alt)as A;unfold Yn in A;rewrite Ptr in A;injection A as<-.
assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YhZK parts records others zones)as Shrink.
set(common:=fun v=>records v/\others v).
pose proof(YhZJ s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,YeE s hp dir parts common zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(YwD s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
set(ext:=YwV parts hp top).
assert(Shape:ext=parts \/ (ext=Yqg parts hp top/\w2n hp+24<=w2n top)).
{ unfold ext,YwV;destruct(decide _);auto. }
pose proof(Yp0 s t hp top dir parts ext common zones Both M Dom Byte Stop Grow Shape Accounts Pieces)as Dt.
assert(Extend:forall b len,YcI parts records zones b len ->YcI ext common zones b len).
{ intros b len P;destruct(Shrink b len P)as((p&size&Cover&L&R) &Separated).
split;[exists p,size;split;[unfold ext,YwV;destruct(decide _);[left|];exact Cover|lia]|exact Separated]. }
exists top,ext,common,zones,(List.map(YiiR row)old),(List.map(YiiR row)fresh),index.
do 4(split;[assumption|]).
split.
- refine(Yf06 t top _ owns _(fun b len P=>Sub b len(or_introl P))_).
refine(YxE t top owns _ _ _ PostGroup);intros;apply in_or_app;now left.
- split.
+intros q I Case.
assert(Pre:List.In q(old++fresh) /\Yq q<>Yq row/\ (List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq q))).
{ destruct Case as[Old|(i&Off&Slot)].
- destruct(YiiT _ _ _ Old)as[(_&r&Ir&Eq)|(O&Diff)].
+contradiction(NoBlock r Ir Eq).
+split;[apply in_or_app;now left|auto].
- assert(SlotS:Yj s tx i=Word(Yq q)).
{ unfold Yj in*;rewrite<-Slot;symmetry;apply Cells.
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite<-List.map_app in I.
destruct(YiiT _ _ _ I)as[(-> &_)|(O&Diff)].
+contradiction(NoMark i Off SlotS).
+split;[exact O|split;[exact Diff|right;exists i;auto]]. }
destruct Pre as(Iq&Diff&StrongQ).
exact(YeLh s t hp top q(Strong q Iq StrongQ)Grow Dom Byte(fun b len a S=>RowWords q Iq Diff b len a S)).
+split.
*intros q I;destruct(Pick q I)as(r&Ir&Eq&Move).
exact(Yer7 s t hp top dir parts common zones r q Both(fun b len P=>Shrink b len(Sep r Ir b len P)) (ReadyNew q I)Eq Move).
*split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(YeLh s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split.
++intros b len c k[Prefix|[Record|(q&I&Seg)]]Sg.
**exact(Apart b len c k(or_introl Prefix)Sg).
**exact(Apart b len c k(or_intror(or_introl Record))Sg).
**destruct(Pick q I)as(r&Ir&Eq&Move).
destruct(YiiQ t hp top r q(ReadyNew q I)Eq Move b len Seg)as[Old|Above].
--- apply(Apart b len c k);[right;right;exists r;auto|exact Sg].
--- right;pose proof(YerS s hp index Ready c k Sg);lia.
++split;[exact Scratch|split].
**intros b len P;exact(Extend b len(Safe b len P)).
**split.
--- destruct Floor as(L&R&Z);split;[exact L|split].
+++intros ad[AA _];exact(R ad AA).
+++intros ad k b len[AA _];exact(Z ad k b len AA).
--- split;[exact(N.le_trans _ _ _ Bound Grow)|split].
+++destruct Regions as(C&D&E&G&I).
exact(conj(Extend _ _ C)(conj(Extend _ _ D)(conj(Extend _ _ E)(conj(Extend _ _ G)(Extend _ _ I))))).
+++exact(conj(Extend _ _ Registered)IndexAway).
Qed.
End Qcc9.
Module QccA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa7 Qau QaL Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdg QkQ Qiq QaE QZ QaP.
Import QcI QtC Qon QHA QjI Qfj QOT Qac QJe Qady QbkO Qcv.
Theorem YiiW {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer ->YAI s hp outer key ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall last row,Ybj t last row ->Yq row=Yq outer ->row=outer \/table_stride row=table_stride outer/\w2n hp<=w2n(array_keys(table_arrays_at row)).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(Y0e _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjf s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
intros last row Ready Id.
assert(R:YaR en next outer)by exact(YrJ en hp next outer(YeM s en hp outer Row Dom Byte Old)(proj1 Grow)).
assert(Same:YaR fin next outer ->row=outer).
{ intros Same;exact(Ya8 t last next row outer Ready(proj1(YiF fin t next outer Frame Same))Id). }
assert(Move:forall ns ord ht,YaR fin ht(relocated_row outer next ns ord) ->table_stride row=table_stride outer/\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros ns ord ht Live.
rewrite(Ya8 t last ht row _ Ready(proj1(YiF fin t ht _ Frame Live))Id).
split;[reflexivity|exact(proj1 Grow)]. }
destruct Query as[Query|(High&KeyFit)].
2:{ destruct(YdEM en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[OldRow|(ns&ord&ht&Ht&_&Moved)].
- left;exact(Same OldRow).
- right;exact(Move ns ord ht Moved). }
assert(Q:Yej en(Yq outer) \/YpJ(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yej,Yj in*;rewrite(Old(Yq outer)88);[exact Empty|left;auto|].
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct Q as[Z|Res].
- left;exact(Same(proj2(Yd4H en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))).
- destruct(YeIE en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[OldRow|(ns&ord&ht&Ht&_&Moved)].
+left;exact(Same OldRow).
+right;exact(Move ns ord ht Moved).
Qed.
End QccA.
Module QccB.
Import Qa7 QbU6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaD QbU7 QbU9 QeB QT Qag QU Qa8 QaE QQ QaL QN Qar Qau QG3 QGh Qae QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbU6 QZ QT QU QaxR Qdg QOV Qaa QCA QaE QaK QQ QN4 QIU Qab QTz QOT Qbi QaL QN Qar Qau QQo QGh Qae Qfj QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbkO Qba8 QccA.
Local Lemma YiiX {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->YAI s hp target key ->Ya s(strlit "t")(Yq target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Ydc s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yav row=Yav target/\ YaR t top row/\Ydc t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr[Q|[High End]]T K V Group Ne Bounds Log Run.
- exact(YgGy s t hp log target key val ret owns peers M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run).
- exact(YgTO s t hp log target key val ret owns peers M H Fit J Cap Tr High End T K V Group Ne Bounds Log Run).
Qed.
Local Lemma YiiY {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->YAI s hp target key ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")key ->Ydc s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yqo,s)=(None,t) ->exists top row src,Yn t top/\YaR t top row/\(row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yav row=Yav target/\ Yq src=hp/\Yav src=32/\YaR t top src/\Yej t(Yq src) /\ Ya t(strlit "inner")(Yq src) /\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ Ydc t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yq src<>Yq q) /\ (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIA mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Ydc en h owns(target::src::peers)).
{ eapply(Yls mid en h h owns _(YeWd mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaR en h target).
{ apply(YrJ en hp h target);[apply(YeM s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YC5 s hp target b len Tr Seg);unfold YA in W;lia. }
assert(Qe:YAI en h target key).
{ destruct Q as[Q|High];[left|now right]. destruct Q as[Z|(Allocated&Pre&Apart)].
- left;unfold Yej,Yj;rewrite Old;[exact Z|].
pose proof(YC5 s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yq target<>Yq q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YiiX en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne' ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Rel:row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ assert(Away:Yau(fun b n=>b=log/\n=YP)target).
{ intros b n c k[-> ->]Seg;exact(proj2(proj1 Group target(or_introl eq_refl))_ _ _ _ Log Seg). }
destruct(YiiW en fin h log target key hp rv Re He(proj2 Span)ltac:(pose proof(w2n_lt hp);specialize(Bounds _ _ Log);lia)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Away Qe Me Tab Key Val Ev top row(proj1 Done)Id)as[Same|(Stride&High)];[now left|right;split;[exact Stride|lia]]. }
assert(Same:forall b len a,YV src b len ->YA b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yao mid(Yq src)24(n2w 0))by(rewrite Addr;exact(YeIL s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeIf mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yn(Yl t)top);rewrite Exit;exact P|].
split;[exact(YiF fin t top row Exit Done)|].
split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]]].
split;[exact(YrJ t h top src(YeM mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yej,Yj;rewrite(Same(Yq src)88);[exact Empty|left;auto|].
unfold YA;rewrite Addr,Yo by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(Yls fin t top top owns _(YeWd fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YA in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcF s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YA in W;lia))).
Qed.
Theorem YiiZ {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->YAI s hp target key ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")key ->Ydc s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->Ya s(strlit "key")valuekey ->eval s YEw=Some(ValWord(n2w 1)) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->exists top row src,Yn t top/\YaR t top row/\(row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yav row=Yav target/\ Yq src=hp/\Yav src=32/\YaR t top src/\ Ydc t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yq src<>Yq q) /\ (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yqo,s)=(None,u))in Sel.
destruct(YiiY s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)as(h&row&src&Ptr&TrRow&Rel&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7r k ->keeps_key k Ydu Yqo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yap _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgH1 u t h log src valuekey ret owns(row::peers) (YI _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
assert(EndRow:YaR t top row).
{ destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
apply(YrJ t h top row);[apply(YeM u t h row TrRow D B)|lia].
intros b len a;exact(Rest' row b len a(or_introl eq_refl)). }
exists top,row,updated;split;[exact Pt|split;[exact EndRow|]]. split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QccB.
Module QccC.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbk QZ QkU Qaa Qcv Qaz5 QN Qar Qau QaT Qae QdS QbA Qa0 Qfj QcI Qcu.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma Yiia {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns row:YHg s bs tx msg fence first hp old fresh warm owns ->YaR t top row -> (forall r,List.In r(old++fresh) ->Yq r=Yq row ->Yav r=Yav row) -> (forall a,YA bs 80 a \/YA tx 72 a ->memory t a=memory s a) -> (forall r,List.In r(old++fresh) ->Yq r<>Yq row ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->Yaw s ->Yaw t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Done Width Cold Peer Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yn in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaJ) ->Yj s base(record_offset spec)=Word(Yq r) ->YaR s hp r ->exists q,Yq q=Yq r/\Yav q=Yav r/\YaR t top q).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\ Yj s base(record_offset spec)=Word(Yq item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybo s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
subst item;destruct(decide(Yq r=Yq row))as[Same|Diff].
- exists row;exact(conj(eq_sym Same)(conj(eq_sym(Width r I Same))Done)).
- exists r;split;[reflexivity|split;[reflexivity|]];apply(Yrr t hp top r Grow);apply(YeM s t hp r Tr Dom Byte).
exact(Peer r I Diff). }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yh7 s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
destruct(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)as(next&Id&_&Ready).
exists top,next;split;[exact Stop|split;[now rewrite Id,Cells|exact Ready]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
destruct(Row bs YaJ q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)as(next&Id&Size&Ready).
exists top,next;split;[exact Stop|split].
+rewrite Id.
destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+exact(conj Ready(eq_trans Size Wb)).
Qed.
End QccC.
Module QccD.
Import Qa8 Qc66.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaC QbkO QbUN QbUM QbUI QU QPg QQD Qvk QaE QQ Qcv QaL QN Qar Qau QG3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbW Qk9 Qaz5 QcF Qcu QbOW Qey Qat Qew Qag Qdw Qab Qad.
Import panProps.
Import Qcc9 QccB QccC Qcc8 Qa7.
Theorem Yiib {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret cell dir floor packet bytes(wide X:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes/\Yaw u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) -> (forall b len,X b len ->wide b len) ->YbV bs tx log bo arr floor ->mapped s ->G s ->Yfv dir(w2n arr+128)(w2n tx)X s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->YGO s tx prior log kb address(w2n tx)items hp outer registry count ->Ya s(strlit "key")kb ->Ya s(strlit "addr")target ->Ya s(strlit "outer")address -> (w2n target<=w2n log \/YAI s hp outer target) ->eval s YEw=Some(ValWord(n2w 1)) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B&JB&BA&AT&AF)M((Wide&Cat) &Links)Read(pr& (rn&_&_&_&_&_&Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)K Addr Table Query Miss Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Wide as(top&old&fresh&warm&Full).
change(YHg s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Lay:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_&Ah&L&_&_&_&_&_&_&_&Block&Tx&Warm& (Gr&Sep) &ND&Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A&C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof Full as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_&Bounds).
set(active:=(old++fresh)++warm)in*.
destruct(YeWu s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YAI s hp outer target).
{ destruct Query as[Early|Q];[left;exact(YgHM s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YUp outer active).
assert(Group:Ydc s hp wide(outer::rest)).
{ refine(YxE s hp wide active _ _ Gr).
intros q[<-|I0];[exact InO|exact(proj1(proj1(YsL _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yq outer<>Yq q)by(intros q I;exact(not_eq_sym(proj2(proj1(YsL _ _ _)I)))).
assert(Log:wide log YP)by(apply Sub;left;left;right;right;right;left;right;split;reflexivity).
destruct(YiiZ s t hp log outer target kb ret wide rest M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Done&Rel&Align&Grow&Eq&Size&New&_&_&Gt&Unique&Keep&Peers).
assert(Sizes:forall q,List.In q active ->Yq q=Yq row ->Yav q=Yav row/\table_stride q=table_stride row).
{ intros q I E;rewrite(Ya8 s hp hp q outer(proj1(proj1 Gr q I))(proj1 Ro)(eq_trans E Eq)).
split;[exact(eq_sym Size)|destruct Rel as[->|[Stride _]];congruence]. }
assert(Moves:forall q,List.In q(old++fresh) ->Yq q=Yq row ->row=q \/w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros q I E;rewrite(Ya8 s hp hp q outer(proj1(proj1 Gr q(List.in_or_app _ _ _(or_introl I))))(proj1 Ro)(eq_trans E Eq)).
destruct Rel as[R|[_ R]];auto. }
assert(Cells:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a ->memory t a=memory s a).
{ intros a[C|[C|C]].
- apply(Keep bs 80 a);[apply Sub;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[apply Sub;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[apply Sub;right;auto|right;lia|unfold YA in*;lia]. }
assert(Other:forall r,List.In r(old++fresh) ->Yq r<>Yq row ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I Ne b len a;apply Peers with(q:=r);unfold rest;apply YsL;split;[apply List.in_or_app;now left|congruence]. }
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yap(strlit "bs")Ydu _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yap(strlit "ts")YhUm _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(Span:w2n hp<=w2n stop<=w2n Yy)by lia.
assert(After:Ydc t stop wide(row::YUp row active)).
{ refine(YxE t stop wide _ _ _ Gt).
intros q[<-|I];[right;now left|right;right].
apply YsL in I as(A&D);apply YsL;split;[exact A|congruence]. }
pose proof(YiiU s bs tx msg fence first hp old fresh warm wide row Full t stop Pt Align Span BG TG Dom Byte Cells Sizes After)as Post.
split.
- split.
+exists stop,(List.map(YiiR row)old),(List.map(YiiR row)fresh),(List.map(YiiR row)warm);exact Post.
+refine(YiiV s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm(w2n tx)parts records zones ix row M Cat Full Sub Post _ Moves(fun a C=>Cells a(or_intror(or_introl C)))Other Pt(proj1 Span)_ _ Dom Byte Frozen _).
*rewrite Eq;exact(proj2 Slot).
*refine(Yap(strlit "bal_accounts")YhK _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yrp,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*intros b len Pick a C;destruct(Areas b len Pick)as(O&Lo&_);refine(Keep b len a(Incl b len O)_ C);right;lia.
- refine(Yiia s t bs tx msg fence first hp stop old fresh warm wide row Full Done _ _ Other Pt(proj1 Span) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
+intros q I E;exact(proj1(Sizes q(List.in_or_app _ _ _(or_introl I))E)).
+intros a[C|C];apply Cells;auto.
Qed.
End QccD.
Module QccE.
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
Import QgW QbaI Qb3 QZ QU Qvk QaE QQ Qcv QcJw Qau QaxJ QaT QbA Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Import Qcc6 QccD QcZk Qk9 QcF Qcu Qat QaC Qdw QG3 QeY.
Theorem Yiic {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address items target ret X cell dir floor packet(stop:word 64)(wide:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) -> (forall b len,X b len ->wide b len) ->YbV bs tx log bo arr floor ->G s ->Yfv dir(w2n arr+128)(w2n tx)X s ->mapped s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeIM,s)=(Some(panSem.Return ret),t) -> (forall q,List.In q items ->Yau X q) ->G t.
Proof.
intros builder G Sub Incl Bounds Gs Read M R B A Addr Key Table Pos Run Away.
pose proof(Yet s bs tx msg fence first X wide(proj1(proj1 Gs))Incl)as RX.
destruct(Yhyp s t bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s en Entry Gs)as Ge.
pose proof(Yow _ _ _ _ s en Entry Read)as Ce.
refine(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide fin t Exit _).
destruct(classic(eval en YEw=Some(ValWord(n2w 1))))as[Miss|Hit].
2:{ exact(YiiN en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Away Selected K Hit Update). }
refine(Yiib en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Selected K Ad T _ Miss Update).
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgTf en bs tx msg fence first hp outer target(Ycf s en bs tx msg fence first target(Ya3 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya3 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yav outer=20).
{ destruct(Ybo _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QccE.
Module QccF.
Import QbU1 QbU0 Qcp Qcc4 Qcc5 QccE QcZk Qx1 Qd2 Qay Qcu Qad Qk9 Qdw QcF QaC.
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
Import QjC QbZG QgW QbZn Qb3 Qba2 Qih Qat QZ QT Qan QaF Qao Qni Qgy QQ Qt5 Qod Qai Qaq QJ Qb0 Qeq QcKj QcKX QfL Qud QY QN SiteTracker QG Qad.
Import QaE Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiid input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall a len,YS bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->YbV bs tx log bo arr floor ->YgM start Yz sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->owns packet(w2n stop-w2n packet) -> (forall b len,X b len ->owns b len) ->G x ->R x -> (Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z) /\ (forall rec,Ya6 x ev rec ->Ya6 z ev rec).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle G R Sub Bounds(out&InitOut&Root)Nib Sp Pl Gap Space Packet Incl Rx Reads.
enough(Post:G z/\ (forall rec,Ya6 x ev rec ->Ya6 z ev rec)).
{ split;[|exact(proj2 Post)].
refine(YiiL input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet stop owns D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle Sub Bounds Rx Reads(proj1 Post)). }
destruct Track as(Input&Mode0).
destruct(YSO h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(YAh x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdY x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi15 x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) (Ya3 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Yci s bs tx msg fence first target)in Query.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb1 s bs tx) \/ (account_key_phase true s tx target/\Yfm s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qgy.Yec s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygl s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
assert(Away:forall q,List.In q inner ->Yau X q).
{ intros q I b n0 d size O;exact(Sep q I b n0 d size(or_introl O)). }
enough(RowsPost:G z/\ (forall child rec,YH child ->Ya6 s child rec ->YFU s ->Ya6 z child rec)).
{ split;[exact(proj1 RowsPost)|].
intros rec Live.
exact(proj2 RowsPost ev rec Fr(Yra x s ev rec eq_refl Live) (YgGp x args ls rt(Yda _ _ _ _(proj1 Map)At)En)). }
refine(YiiM input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first first address inner target kb v X sys cell dir floor packet stop owns D Sys(reached_trans _ _ _ _ _ _ Path Visit)U Pair Rows RT Away Room Low B L Addr Key ModeKey Run Time Query(ex_intro _ out(conj InitOut(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path Visit))))Nib Sp Pl Bounds Gap Space _(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x s eq_refl Rx) (Yow _ _ _ _ x s eq_refl Reads)_).
- intros b len[A|(-> & ->)];[exact(Sub b len A)|exact Packet].
- intros en fin M Ge Ce Re Ad K Ox Pos Tail.
exact(Yiic en fin bs pl rows n bo arr tx log buf msg fence first first kb address inner target v X cell dir floor packet stop owns Sub Incl Bounds Ge Ce M Re B L Ad K Ox Pos Tail Away).
Qed.
End QccF.
Module QccG.
Import QbUw QbVQ QbVP Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QPE QbUu QbUv Qih QT Qcl Qao Qcd QaU QAJ QpX QQ QbO Qac QdH Qaq QJ QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yiie {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlP x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YXl ->lreach opcode h site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) -> (forall site f args x body ls rt v z,List.In f YXl ->lreach opcode h site x ->YN site f args ->P x ->Ya6 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya6 z ev rec) ->P h ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t/\Ya6 t ev rec.
Proof.
intros M Ev Fr Move Write Stack Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB L))Ev). }
refine(YET opcode h(fun u=>P u/\Ya6 u ev rec)YKb YgIB M _ _ _ YgIC r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px&Sx);split;[|exact(YiC x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px&Sx)Body Flow.
split;[|exact(YgIw h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ L)) (YgID h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px&Sx)En Body Flow.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgIB in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact(YiC x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+split;[|exact(YgIv x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(Y2v x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgIE f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[|exact(Stack site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia))].
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QccG.
Module QccH.
Import QbUw QccG QbVR QPE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbVP QbVQ QbIR QZ QT Qww Qaa Qao Qhq QaU QQ Qbb Qcp Qaq QJ QN SiteTracker Qay Qbx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yiif {F}(h t:state 64 F)ev rec r lower kb bs(P:state 64 F->Prop):mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlP x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YXl ->lreach opcode h site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z,List.In f YgIy ->lreach opcode h site x ->YN site f args ->P x ->Ya6 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya6 z ev rec) ->P h ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t/\Ya6 t ev rec.
Proof.
intros M Ev Fr Move Step Key Fit Room Sk Write Pre Init Run Good Time.
refine(Yiie h t ev rec P r lower M Ev Fr Move Step _ Pre Init Run Good Time).
intros site f args x body ls rt v z W L Here Ix Px En Body Bound.
assert(NoWrap:w2n(YD bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdS x z(w2n kb)32 \/YdS x z(w2n(YD bs))52) \/Ya6 z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(Yxa guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Yda _ _ _ _(proj1 M)L)as C.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Ix Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(YgIu x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yo;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QccH.
Module QccI.
Import QccH QbVR Qcp Qac QaC QcZl.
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
Import QbhA QbNm Qyx QbhN QbUY QbUb QbUw QbUc QbNi QFh Qat QT Qcl Qao QaE QaU QAJ QQ Qa9 Qaq QJ QfL Qud QN SiteTracker Qay Qbx Qad.
Import QcUk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QrL QlO QcZm QcZk QcXA Qk9 Qat QcF Qcu Qdw QbS Qae Qad Qab.
Import QcZg Qb4d Qyr QPE.
Theorem Yiig(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in let I:=fun x=>Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G x/\Read x in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n arr+128 ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t/\ (forall rec,Ya6 h ev rec ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall site f args x body ls rt v z,List.In f YgIy ->lreach opcode h site x ->YN site f args ->I x ->Ya6 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya6 z ev rec) ->Ya6 t ev rec).
Proof.
intros builder G Read I Sub Room Bounds AreaBound M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0K bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YN2 dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->YlP x y ->I x ->I y).
{ intros x y Mx Op(Pre&Rx&C).
pose proof Op as(Gl&D&B&W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry&Cy).
exact(conj(YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
enough(Step:forall site f args x body ls rt v z,List.In f YXl ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z).
{ split;[exact(YgIF h t ev I r lower M Ev Fr Move Step Init Run Good Time)|].
intros rec Stack Fit RoomSk Keep.
exact(proj2(Yiif h t ev rec r lower kb bs I M Ev Fr Move Step Kb Fit RoomSk All Keep Init Stack Run Good Time)). }
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YXl List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof Pre as(Bundle&Rx&ReadX).
destruct Bundle as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ylq x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
destruct(YH0 h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct Eff as[S|W].
{ refine(Move x z Mx _ Pre).
refine(conj Gl(conj D(conj B _))). intros a EndA;apply S;intro Bad;pose proof(Yux ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia. }
split.
2:{ assert(Rz:Read z).
{ refine(YN2 dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yn;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly&_);pose proof Bounds as(_&JBound&ArrBound&_);destruct W as[W|W];apply W;right;lia. }
split;[|exact Rz].
destruct W as[Words|Block].
2:{ exact(Yieu x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ Mx Gl D B Block(fun p len O=>Sub p len(or_introl O))AreaBound Bounds Rx). }
pose proof Bounds as(_&JBound&ArrBound&TxBound&FloorBound).
assert(SafePrefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0&os&fs&warm0&H&Al&Max&BL&TL&MF0&Fst&Limit&_).
split.
*refine(Yeqm x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) (w2n bs) (path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (proj1 Rx)SafePrefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YOt x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs) (proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror SafePrefix)_(proj2 Rx)).
-- unfold Yn;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
}
destruct(Ygla x z bs pl rows n bo arr tx log builder msg fence first ws item kb K88 KB Order Prefix Gl D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YJB x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ sel RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y7o x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb K88 ltac:(lia)Before After Gl D B Early Rows).
++exact(YDR x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After Gl D B Block Rows).
Qed.
End QccI.
Module QccJ.
Import Qat.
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
Import QaC QbIP QT Qxm FirstDirectRows Qww Qao Qhq QqW QdI QQ Qa9 Qha Qbb Qac Qaq QJ Qab QjQ QN Qau SiteTracker Qay Qbx QaT.
Import QCA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcZj Qk9 QcZk QcZl QcF Qcu Qdw QlO QeY Qab.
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
Import Qjn Qat QT Qxm Qww Qao Qhq QaE QdI QQ Qa9 Qac Qaq QJ QcJt QfL QN SiteTracker Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcUp.
Theorem Yiih(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache(sel owns:word 64->N->Prop)site args body ls rt v cell dir floor packet(stop:word 64):let builder:=BuilderKeyBuffer buf in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb sel ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) -> (forall p len,sel p len ->owns p len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->G x ->Read x ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G z/\Read z.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run G Read Sub Incl Early Bounds Rx ReadX.
split;[exact(proj1(YiTC h x z bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache sel site args body ls rt v M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run))|].
destruct(proj1(Yhyl h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x e eq_refl Rx)as Rc.
destruct(Yiez e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v cell dir floor packet _ owns sel ltac:(lia)Mx Fr Name(All site x Lex) (YiU x e fl ev c d eq_refl Car)L Order(Yet e bs tx msg fence first _ owns(proj1(proj1 Rc))Sub)Run Sub Early Bounds Incl(conj(proj1 Rc)(conj(proj2 Rc)(Yow _ _ _ _ x e eq_refl ReadX))))as(R&LinksZ&ReadZ).
exact(conj(conj R LinksZ)ReadZ).
Qed.
End QccJ.
Module QccK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qc4 QJ QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import list.
Import QbFO Qjn QZQ QcK1 QcK3 QaF Qai QG Qb0 Qau Qa9 Qbx Qay QQ Qah Qac QY SiteTracker QaL.
Import ListNotations.
Import QcK4 QaC QbhA Qb3 Qar QaQ Qat.
Import lemmas.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YfU c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya5 start ws ->w2n ws<=w2n base ->Yau(YhzC base len)item ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->216<=w2n bs ->YZ c bs tx msg fence first X ->X base len ->w2n(YD bs)+64<=w2n base ->YA base len watch ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yam c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order ltac:(unfold YA in Cell;lia)_ _ Run).
- intros x Rx G Dm B W.
pose proof(YJB c x(n2w 88)bs pl rows n bo arr tx log builder msg fence first RM(N.le_refl 88)Floor Order G Dm B(fun p _ _ H=>W p H)X RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(YiM x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QccK.
Module QccL.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZQ QcC Qb9g Qb9S QbTd Qci Qag QP7 Qaw Qb9H QaF Qah QgF Qey QQ Qac Qai Q6B Qaq QJ Qb0 QcKg Qcr QY Qbi QN Qar Qau QG Qae Qan QcKh.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qeh Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qey QQ Qac Qab QJ QaL QN Qar Qae.
Open Scope N_scope.
Import Qbi Qa7 QaT.
Import QcXC Qk9 QcSH Qaz5 QcF Qcu QbOW QcXD Ql6.
Theorem Yiii input ctxt s0 fuel sys s t lower ws item bs pl rows n bo arr tx log buf msg fence first ret cell dir floor packet bytes(owns sel:word 64->N->Prop)hp old fresh warm:let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->Yaz s ws item ->YgGA s ws ->YHg s bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Yau(read_segments bs tx msg((old++fresh)++warm))item ->Yfv dir(w2n arr+128) (w2n tx)sel s ->Yf2 sel s ->(forall b len,sel b len ->24<=len) ->w2n bs<=w2n arr+128 ->G s ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros builder G D start Sys At U P Work WS Live Reader Lay Sub Away Read ClearCache Sizes Early((_&Cat) &Links)Run Time.
pose proof Live as(h&Ptr&_&_&Min&WC).
set(tables:=(old++fresh)++warm)in*.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Group:Ydc s hp(YS bs pl rows n bo arr tx log builder fence first)tables).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&Sep);split;[exact R|].
intros b len x size O Seg;exact(Sep b len x size(Sub b len O)Seg). }
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
set(X:=fun b len=>read_segments bs tx msg tables b len \/ (YeE s hp dir parts records zones b len \/YV ix b len)).
assert(Clear:Yau X item).
{ intros b len x size[R|R]Seg;[exact(Away b len x size R Seg)|].
exact(ClearCache ws item Live b len(proj1(Areas b len R))x size Seg). }
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y9D input ctxt s0 fuel sys Ycs s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|Selected];try solve[lia].
2:{ destruct(Areas b len Selected)as(Pick&Lo&Hi);specialize(Sizes b len Pick);lia. }
pose proof(Yf26 s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcF s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi1i input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&AwayPost&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgD s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(Ycs,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf31 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9g.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycs,s)(proj1 Ms)AtKey _ _ Run). }
destruct(YhV Ycs s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:forall b len a,X b len ->YA b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YA in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
assert(Cells:forall a,YiD bs tx msg tables a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C]. }
assert(Cold:forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;unfold Yf31;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;unfold Yf31;cbn;tauto).
split.
- split.
+refine(YiYj s bs tx msg fence first hp old fresh warm owns Lay t stop Top Al Span BG TG Dom Byte _).
exact Cells.
+refine(YiYi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp stop old fresh warm(w2n tx)parts records zones ix Ms Cat Lay Cold Top(proj1 Span) (Names _ _) (Names _ _)Dom Byte Frozen _).
*unfold Yf31;cbn;tauto.
*unfold Yf31;cbn;tauto.
*intros b len Pick a C;exact(Frame b len a(or_intror Pick)C).
- exact(YiM7 s t bs tx msg fence first hp stop old fresh warm owns Lay Cold Top(proj1 Span) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QccL.
Module QccM.
Import List.
Import QbS.
Import ListNotations.
Import QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qbk QT QU Qb4E QcK QQ QdZ Qb96 QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaC QbNI QbNJ Qb94 Qat QZ QcZs QcF Qau Qae Qa0 QcI Qcu Qfj QXO.
Import Qqa QbhK QcZk.
Theorem Yiij {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop key result(owns:word 64->N->Prop):let G:=fun u=>YbB u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped s ->Yg6 s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G s ->G t.
Proof.
intros G Sub M Ready K Run Init.
pose proof(proj1(proj1 Init))as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YglN s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpK s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YiF s en h r Entry Row)Q)). }
destruct(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s en Entry Init)as(Live&Links).
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin t Exit).
split.
- exact(proj1(YifB en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop tab key(n2w 1)ret owns Sub Me Live(or_introl SlotE) (Yfv6 en owns tab key TargetE)T Key V Body)).
- assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
exact(Yf1a en fin bs tx msg fence first owns true YaJ tab key(n2w 1)ret(proj1 Live)B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)SlotE Me T Key V(or_introl TargetE)Body).
Qed.
End QccM.
Module QccN.
Import QcXA Qk9 QbW Qa2 QhF Qyx Qhb QeY QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QaC QhH QbNu Qjn Qhb Qyx QbhK QbFO QbFM QT QEa QU Qbc Qd8 FirstDirectRows Qww Qhq QQ Qa9 Qbb Qab QcKr QN Qar SiteTracker Qay Qbx QHD QbAE Qae Qaz.
Import QjQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QN QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qhl Qar Qau Qa0 Qae QZ Qa7 QaT QU QbS QbA QaP.
Import lemmas.
Import Qb7Q QhH Qat Qez.
Import alignment.
Import QcZg Qca4 QcZk Qdw QcF Qcu.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem Yiik(c t:state 64 F)addr v:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->G c ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfU c YCw mid/\ evaluate(YCw,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\ Ya mid(strlit "addr")addr/\G mid/\(Yg6 c bs addr ->Yg6 mid bs addr) /\ (forall w item kb sel,88<=w2n w ->YbQ c w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ych c w bs ->Yfv dir(w2n arr+128) (w2n tx)sel c -> (forall b len,sel b len ->owns b len) ->YbQ mid w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ych mid w bs/\Yfv dir(w2n arr+128) (w2n tx)sel mid).
Proof.
intros M Addr Sk Order Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
pose proof(proj1 M)as C.
cbn[YfU Yh guestFn_get_storage body]in Run.
destruct(Yxj YfU c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YB3)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(Yieu c x1 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Bounds Inv)as Iu.
assert(Mu:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(K:Ya x1(strlit "k")(YD bs))by apply YaT.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo x1 tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX x1 mid 24 "k" tx(Yq q) (YD bs) (proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x1 en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yq q)).
{ change(Yj(Yl en)tx 24=Word(Yq q));rewrite Entry;exact(proj2 Slot). }
pose proof(Yif0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YifV en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yq q) (YD bs) (n2w 1)r owns spec Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&_).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as EndReg.
split;[exact EndReg|].
set(builder:=BuilderKeyBuffer buf).
assert(Rc0:Yam c bs pl rows n bo arr tx log builder msg fence first)by exact(Yet c bs tx msg fence first _ owns(proj1(proj1 Inv))Sub).
pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhd z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
split.
{ intro Original.
pose proof(YglR c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yii c c1 bs addr eq_refl Original))as Kz.
exact(YglT x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs)Rx(Yii z1 x1 bs addr eq_refl Kz)Mu K Mark). }
intros w item kb sel Low Cache Placed Read Inc.
pose proof(proj1 Iu)as(Tables&_).
pose proof Tables as(hp&os0&fs0&wa0&H&Al&Lim&_&_&_&_&_&Bsg&Tsg&_).
destruct(proj2 Iu bs tx Bsg Tsg)as(_&Fields&_).
destruct(Yi2C x1 mid bs tx msg fence first owns ltac:(apply Sub;left;left;left;auto)ltac:(apply Sub;left;right;auto)ltac:(apply Sub;right;auto)Mu Tables ltac:(apply Sub;left;apply active_key_region) (Fields(Build_record_table 24 52 56 32)ltac:(cbn;tauto))Order K Mark)as(_&Hold&Preserve).
split;[exact(Preserve w item kb pl rows n bo arr log builder(Y4W c x1 w item kb bs pl rows n bo arr tx log builder msg fence first Cache Order G1 D1 B1 U1))|].
split.
+refine(Yhn c mid w bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros a LowA HighA;transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[apply Sub;left;left;do 5 right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
*apply U1;left;destruct Order;lia.
+destruct(Yf65(Yd5 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mu H Al Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(Gx:globals x1=globals c)by exact G1.
refine(YN2 dir tx(w2n arr+128)sel c mid M Read _(eq_trans Dom D1) (eq_trans Byte B1)_ _ _).
*intros h1 E;unfold Yn in E,H;rewrite Gx,E in H;injection H as<-;exists top;auto.
*transitivity(FLOOKUP(globals x1)(strlit "bal_accounts"));[|now rewrite Gx].
exact(YbP _ _(@YnB F(strlit "bal_accounts")) (Yd5 24 "k")ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
*transitivity(FLOOKUP(globals x1)(Yaf false));[|now rewrite Gx].
exact(YbP _ _(@YnB F(Yaf false)) (Yd5 24 "k")ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
*intros b0 len O Lo _ a Cell;rewrite(Hold b0 len a(Inc b0 len O)Cell).
apply U1;right;unfold YA in Cell;lia.
Qed.
End Lookup.
End QccN.
Module QccO.
Import QbS.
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
Import QFe Qjn Qhb QbTF QbhK QbhQ QbhL QbFO QbO6 QT QU QaF Qah QQ Qa9 Qac Qai Q6B Qaf QJ QaW Qb0 Qab QeG QcKd QcKe QN Qar Qau QG Qae QjQ QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZQ QaF Qah QQ Qa9 Qac Qai Q6B QJ Qb0 QN Qar Qau QG Qae QeG Qfk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbW Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qiq QQ Qac Qab QJ QN Qar Qae.
Open Scope N_scope.
Import Qa7 QaT.
Import Qk9 QcF Qcu QbOW Ql6 QccL QccM QcXA QcZk QpU Qa2 QhF QbAE Qat.
Theorem Yiil body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(body=Yh guestFn_get_storage_original \/body=YCw) ->reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yt4 bs tx msg item ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->Yfv dir(w2n arr+128) (w2n tx)sel c ->Yf2 sel c -> (forall b len,sel b len ->owns b len) ->w2n bs<=w2n arr+128 ->G c ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->G t.
Proof.
intros builder G D start Choice Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Early Init Run Cut.
assert(Frame:forall u z,Yl z=Yl u ->G u ->G z)by(intros u z;apply(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,reached Yz sys(Yh guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl before=Yl fin/\Ya before(strlit "addr")addr/\ reached Yz sys Ycs before/\evaluate(Ycs,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(Y1O _ sys c t addr v At(YJ _ _(proj1 Ms)_ _ At)Addr Run).
- exact(YfxV _ sys c t addr v At(YJ _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- exact(Frame c t E Init).
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yii c mark bs addr Entry Key)as Rk.
pose proof(Y4b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1a c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaP _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1c input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
pose proof(Frame c mark Entry Init)as Rm.
pose proof(Frame marked before Next(Yiij mark marked bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr val owns Sub Mm Rk A Write Rm))as Rb.
assert(Cov:Yfv dir(w2n arr+128)(w2n tx)sel marked).
{ pose proof(proj1(proj1 Rm))as(hp&os&fs&wa&H&Al&Lim&_).
destruct(Yf65(Yh guestFn_record_pre_state_read)mark marked hp(Some(panSem.Return val))ltac:(vm_compute;reflexivity)Mm H Al Lim Write Logic.I)as(top&Ptr&_&Grow&_).
destruct(evaluate_invariants _ _ _ _ Write)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel mark marked Mm(Yow _ _ _ _ c mark Entry Cover)_ Dom Byte _ _ _).
- intros h E;unfold Yn in E,H;rewrite H in E;injection E as<-;exists top;auto.
- exact(YbP _ _(@YnB HostMemory.HostMemory(strlit "bal_accounts")) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- exact(YbP _ _(@YnB HostMemory.HostMemory(Yaf false)) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- intros b len O _ _ a Cell.
exact(proj2(Yglm mark marked bs tx msg fence first addr val owns Mm Rk A Write(proj1(proj1 Rm))ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)ltac:(apply Sub;left;right;auto))b len a(Incl b len O)Cell). }
pose proof(proj1 Cache)as Live.
destruct Cb as(Lb&_&_&hq&old2&fresh2&warm2& (_&_&_&_&_&_&_&_&_&_&Bl2&Tr2&Wa2&G2&_) &Sep).
pose proof(proj1(proj1 Rb))as(hp&old&fresh&warm&Lay).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Bounds).
assert(Eo:old2=old).
{ apply(YhR before hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(YhR before hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(YhR before hq hp msg _ _ _ Wa2 WaT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
apply(Frame done_ t Exit).
refine(Yiii input ctxt s0 k sys before done_ lower ws item bs pl rows n bo arr tx log buf msg fence first v cell dir floor packet _ owns sel hp old fresh warm D Sys Path U P Work WS Lb Ready Lay(fun b len O=>Sub b len(or_introl O))_(Yow _ _ _ _ marked before Next Cov)_(fun b len O=>proj1(proj2(Bounds b len(Incl b len O))))Early Rb Read Time).
+intros b len d size I Seg.
destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
*destruct(proj1(Loc d size Seg));destruct Order;unfold YU;lia.
*exact(proj1(proj2(Loc d size Seg))).
*exact(proj2(proj2(Loc d size Seg))).
*destruct(Sep r In d size b len(or_intror Seg)Part);[right|left];assumption.
+intros w q L;destruct(live_cache_unique before ws item w q Lb L)as(-> & ->);exact(Clear ws item Live).
Qed.
End QccO.
Module QccP.
Import QbS.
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
Import Qjn Qhb QbhK QbFO QT QU QaF Qah QQ Qa9 Qac Qai QJ Qb0 Qab QeG QN Qau QG QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZQ QaF Qah QQ Qa9 Qac Qai QJ Qb0 QY QN Qau QG Qay QeG Qfk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qiq QQ Qac Qab QJ QN.
Open Scope N_scope.
Import Qa7 QaT.
Import Qk9 QcF Qcu QbOW Ql6 QcZk Qat.
Import QccN QccO Qdw SiteTracker Qbx.
Theorem Yiim input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet ->88<=w2n ws ->reached QG.entry_call start Yz sys ->reached Yz sys YfU c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yt4 bs tx msg item ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->Yfv dir(w2n arr+128) (w2n tx)sel c ->Yf2 sel c -> (forall b len,sel b len ->owns b len) ->G c ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->G t.
Proof.
intros builder G D start Sk Early Bounds Room Low Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
destruct(Yiik bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds c t addr v Mc Addr Sk Order Early Init Run)as(mid&last&Path&Tail&Exit&Name&I&Keep&Carry).
destruct(Carry ws item kb sel Low Cache Placed Cover Incl)as(Cm&Pm&Rm).
apply(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last t Exit).
refine(Yiil YCw input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop owns sel D(or_intror eq_refl)Sys(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Path))U P Work WS Cm Pm Loc Order(Keep Key)Name Sub Rm _ Incl ltac:(destruct Order;lia)I Tail Cut).
intros w q L;destruct(live_cache_unique mid ws item w q(proj1 Cm)L)as(-> & ->).
exact(Clear ws item(proj1 Cache)).
Qed.
End QccP.
Module QccQ.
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
Import QbhK QbFO Qr2 QFh Qat QT QU QaF QaE Qa9 Qai QJ Qb0 QcTR QfL QN Qar Qau QG Qay Qbx QcUz QccK QcK5 QcK3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=YfU/\w2n(YD bs)+64<=w2n log/\Ygg c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjh c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr c t/\ forall base len watch,X base len ->w2n(YD bs)+64<=w2n base ->YA base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(YiTQ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT&item&address&inner& (Place&Cache) &_&_&Clear&_).
pose proof(Ylq c ws bs item(proj1 Cache)Place)as(_&Bound).
assert(Low:w2n ws<=w2n base)by(destruct Order;lia).
assert(Sep:Yau(YhzC base len)item).
{ intros u m d size(-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> &_&_&Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia)RT Own High Cell Run).
Qed.
End QccQ.
Module QccR.
Import Qag Qew.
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
Import QbhK QbFO Qr2 Qat QT QU QaF QaE Qa9 Qai QJ Qb0 QcTR QfL QN Qar Qau QG Qay Qbx Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbS.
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
Import QbhK QbFO QT QU QaF Qah QaE QQ Qa9 Qac Qai QJ Qb0 Qab Qcr QN Qar Qau QG Qae QjQ QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZQ Qag QaF Qah QQ Qa9 Qac Qai QJ Qb0 Qcr QN Qar Qau QG Qay Qae Qfk QaE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbW Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU QaE Qiq QQ Qac Qab QJ QN Qar Qae.
Open Scope N_scope.
Import Qa7 QaT.
Import Qk9 QcF Qcu QbOW Ql6 QcXA QcZk Qat.
Import QccN QccO Qdw SiteTracker Qbx.
Import QccP QccQ.
Theorem Yiin body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop(owns sel:word 64->N->Prop):let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->88<=w2n ws ->w2n ws<=w2n bs ->G c ->R c ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=YfU/\w2n(YD bs)+64<=w2n log/\Ygg c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjh c bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yqr c t/\ G t/\R t/\ forall base len watch,sel base len ->w2n(YD bs)+64<=w2n base ->YA base len watch ->memory t watch=memory c watch.
Proof.
intros G R Sub Incl Room Bounds Buffer Low WS Reg Reads D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
pose proof Bounds as(_&JB&BA&_).
assert(Early:w2n(YD bs)+64<=w2n arr+128)by lia.
destruct(history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move&Hold).
refine(conj Next(conj Move(conj _(conj _ Hold)))).
- destruct Init as(_&item&address&inner& (Place&Cache) &Loc&_&Clear&_).
assert(Safe:Yf2 sel c).
{ intros w q Lq;destruct(live_cache_unique c ws item w q(proj1 Cache)Lq)as(-> & ->);exact Clear. }
destruct Choice as[->|(-> &_&_&Sk)].
+exact(Yiil _ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop owns sel D(or_introl eq_refl)Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl ltac:(lia)Reg Run Cut).
+exact(Yiim input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop owns sel D Sk Early Bounds Room Low Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl Reg Run Cut).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel c t Mc Reads _ Dom Byte _ _ _).
+intros h H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YhV body c t(w2n hp)v(proj1 Mc)ltac:(destruct Choice as[->|(-> &_)];reflexivity)ltac:(destruct Choice as[->|(-> &_)];reflexivity)ltac:(destruct Choice as[->|(-> &_)];reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
+refine(Yap(strlit "bal_accounts")YhK _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> &_)];vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> &_)];vm_compute;reflexivity.
+intros b len O Lo _ a Cell;exact(Hold b len a O ltac:(lia)Cell).
Qed.
End QccR.
Module QccS.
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
Import QcC Qjn Qfk QFh Qat QDz Qvk QYA Qo5 Qgz QwJ QaQ Qar Qau QfL Ql6.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiio(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames ->YZ s bs tx msg fence first sel ->Yf2 sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n bs<=w2n log ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Own Clean Ends Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>sel b len \/Yop ws item b len).
assert(Clear:forall q,List.In q inner ->Yau X q).
{ intros q I.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ destruct(Ends b len W)as[Old|[From To]].
2:{ pose proof(proj2(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
unfold YU in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YJa s hp q d size Rq Seg));lia. }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Ylq s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YJa s hp q d size Rq Seg));lia. }
assert(Base:YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split;[exact Own|].
exists item,address,inner.
exact(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj(Clean ws item Cache)(conj Base Clear))))).
Qed.
Theorem Yiip(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames ->YZ s bs tx msg fence first sel ->Yf2 sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n bs<=w2n log ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder Storage Own Clean Ends.
exact(Yiio s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Own Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End QccS.
Module QccT.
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
Import QaC QhH QbhA Qb3 QbIP QbIV QbIQ QbIR QbNp QDO Qi5 Qb1 QZ QT QEa Qxm Qd8 FirstDirectRows Qww QEI Qao QbO4 Qhq QaU QqW QIv Qkt Qtp QcJe QdI QQ Qa9 Qha Qbb QfH Qax Q68 QxQ Qac QaB QdH Qaq QJ Qab QcJh Qbv QjQ QaL QnA QaQ QN Qar Qau SiteTracker QKH Qay Qbx QHD QaT Qae Qaz Qad.
Import QCA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition history_buffer_reservations {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=forall X,YZ x bs tx msg fence first X ->YZ y bs tx msg fence first X/\ forall b len a,X b len ->sel b len ->w2n(YD bs)+64<=w2n b ->YA b len a ->memory y a=memory x a.
Lemma history_buffer_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:Yl y=Yl x ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya3 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.
Lemma history_buffer_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:history_buffer_reservations x y bs tx msg fence first sel ->history_buffer_reservations y z bs tx msg fence first sel ->history_buffer_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.
Lemma history_buffer_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:Ycc x y bs tx msg fence first -> (forall a,w2n(YD bs)+64<=w2n a ->w2n a+8<=w2n Yy ->memory y a=memory x a) ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;lia.
Qed.
  Lemma history_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfp c fl ev a b ->Ybi c ev msg ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->history_buffer_reservations c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YB3 in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBG c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(YiU c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWW x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8O x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhd z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YVR e hp fl ev msg old fresh warm a b _ Wm Gr(YiU z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yq b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
assert(Q:YfwA b hp(YD bs)).
{ right;refine(Yebs hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcU c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycc c e bs tx msg fence first).
{ refine(YJB c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(history_buffer_reservations_trans c e _ bs tx msg fence first(fun _ _=>True) (history_buffer_reservations_low c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(history_buffer_reservations_trans e u2 _ bs tx msg fence first(fun _ _=>True)_(history_buffer_reservations_frame u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfwB e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(YdZ u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
Theorem history_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->Yhxr f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec x ->Pass h x -> (f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yam x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yaa _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x -> (YdS x z(w2n kb)32 \/YdS x z(w2n(YD bs))52) ->Pass x z).
{ intros G W;refine(history_buffer_reservations_low x z _ _ _ _ _ _(YJB x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold Yhxr in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxa guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeV f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfgA h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans x c z bs tx msg fence first _(history_buffer_reservations_frame x c _ _ _ _ _ _ eq_refl)_).
pose proof(history_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(YiU x c fl ev a' b' eq_refl Car)L Order(Yhd x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,YZ x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->w2n(YD bs)+64<=w2n b ->YA b len addr ->memory z addr=memory x addr.
Theorem history_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->history_load_words x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->qbb h ev rec t/\history_load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
  set(Done:=history_load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(Yhxw I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(history_buffer_reservations_frame h h _ _ _ _ _ _ eq_refl))Q Run Good).
- intros x z E D B[Prior|Result];[left|now right].
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yjg x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YXn _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YEu _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(YtW x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDn h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yhy1 h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YA in Cell;lia. }
left;refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End QccT.
Module QccU.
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
Import Qjn Qat QT Qxm Qww Qao Qhq QaE QdI QQ Qa9 Qac Qaq QJ QcJt QfL Qud QN SiteTracker Qay Qbx.
Import QccT Qar Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem history_warm_site(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache X site args body ls rt v:let builder:=BuilderKeyBuffer buf in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YA base len watch ->memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhyl h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(YAh x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as Init.
destruct Init as(RT&_&_&_&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(history_warm_storage e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ltac:(lia)Mx Fr Name(All site x Lex) (YiU x e fl ev c d eq_refl Car)L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I ltac:(lia)Cell).
Qed.
End QccU.
Module QccV.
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
Import QbhA QbNm Qyx QbhN QbUY QbUb QbUw QbUc QbNi QFh Qat QT Qcl Qao QaE QaU QAJ QQ Qa9 Qaq QJ QfL Qud QN SiteTracker Qay Qbx Qad.
Import QcUk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem history_store_flow(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:let I:=fun x=>Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory h watch in w2n watch+8<=scratchStart ->w2n log<=w2n watch ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgIF h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op(Pre&Same).
split;[exact(YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YXl List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre&Motion).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ylq x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
destruct(YH0 h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(Yux ev watch Fr Bad);change(w2n watch+8<=w2n Yy)in Below;lia.
- apply Early;right;lia.
- apply Block;right;lia. }
destruct Eff as[S|W].
+refine(YAh x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)).
*intros a EndA;apply S;intro Bad;pose proof(Yux ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(Ygla x z bs pl rows n bo arr tx log builder msg fence first ws item kb K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YJB x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y7o x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb K88 ltac:(lia)Before After G D B Early Rows).
++exact(YDR x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After G D B Block Rows).
Qed.
End QccV.
Module QccW.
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
Import QbNG QFt Qat QT QU QaF Qao QaE QaU QcK7 QQ Qbd QaA Qcp QJ Qab Qaj QfL QrL QgM QN QJV Qap QcUk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiiq(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X watch:let builder:=BuilderKeyBuffer buf in let I:=fun x=>Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory s watch in w2n watch+8<=scratchStart ->eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->I y/\Ya6 y ev rec) ->evaluate(Yz,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder I Below Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=YaY s(n2w 85)).
pose proof(Yix Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yah r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya6 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YAF Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Same) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\ (forall name,List.In name Yi7 ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\ (forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YU6 u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\ (forall name,List.In name Yi7 ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yfuu bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(YcW y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|exact(YiC y z ev rec(f_equal(@Yx _)SF)Stack)])Call)as(Next& (Dm&Byte&Keys&Words) &_).
now rewrite(Words watch Below).
Qed.
End QccW.
Module QccX.
Import Qri QcbF Qcbc Qcbd Qcbe QfE Qcbf Qkf QcZn QsC QrY Qb9 Qcbv Qjg QdU QJN Qat Qja Qd5 QaF QbR QbI Qah QaE Qqe QQ QbF Qac Qai QJ QeG Ql6 Qcbw Qcbx Qcbg QlL QJx Qgz QwJ QfL QeK QN QG Qaw QcJt QbVR Qx1 Qd2 QaU QccI QccJ QcZk Qk9 QlO QcF QaC Qdw QbS QeY.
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
Import QaC QdU QeY Qat QT Qja Qd5 Qan QaF Qao QbI Qah QaE QfJ QdI QQ QbO Qac Qai QJ Qab QeG QcUs QcKj Qgz QwJ QfL QcUm QcV6 QcUp QcL0 QeK QN SiteTracker QG Qay QaT Qcu.
Import QcV9 QccU QccV Ql6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yiir op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->YcD bs tx msg fence first s ev ->(op=240 \/op=245) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ys2 s msg ->YsS s bs tx msg fence first ->YbC s log ->YfS s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->Yf2 chosen s ->Yfv dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ycp z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf2 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yet s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yoa s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YiiE s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yy9 s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Ywh start s lower M(Qaw.Yab _ _ _ D)U Pair Site ltac:(lia))as Arena.
set(d:=(op=?245)%N).
assert(Which:op=(if d then 245 else 240))by(unfold d;destruct Kind as[->| ->];reflexivity).
assert(Decl:opcode=YfF d)by(unfold opcode;rewrite Which;destruct d;reflexivity).
rewrite Decl in At,Body.
destruct(YihG input ctxt s0 k lower s t h z d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first D U Pair Site Run Time(proj1 X)Fr Gap Buf Arena(proj1 Handles)Target(proj1(proj1 Gs)) (proj2 Gs)Rows Child(proj1 Journal)At E Body Flow)as(Ctx&Sender&_).
destruct(Yiho tag O ws kb root stack tail l input ctxt s0 k lower s t h z ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet stop owns sel D Work(proj1 Work)Before After Pin Buffer Journal U Pair Site At Run Time E Nest X Arena Buf(conj Floor(conj Order Handles))Target C Ctx Body Flow Sender Under Nib Sp Pl Bounds Room Sub Incl(conj Gh(Yow _ _ _ _ s h E Rs)))as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End QccX.
Module QccY.
Import Qcbd Qcbe QfE Qcbf Qkf QcZn QsC QrY Qb9 Qcbv Qjg QdU QJN Qat Qja Qd5 QaF QbR QbI Qah QaE Qqe QQ QbF Qac Qai QJ QeG Ql6 Qcbw Qcbx Qcbg QlL QJx Qgz QwJ QfL QeK QN QG Qaw QcJt QbVR Qx1 Qd2 QaU QccI QccJ QcZk Qk9 QlO QcF QaC Qdw QbS QeY.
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
Import QaC QdU QeY Qat QT Qja Qd5 Qan QaF Qao QbI Qah QaE QfJ QdI QQ QbO Qac Qai QJ Qab QeG QcUs QcKj Qgz QwJ QfL QcUm QcV6 QcUp QcL0 QeK QN SiteTracker QG Qay QaT Qcu.
Import QcV9 QccU QccV Ql6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yiis op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->YcD bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ys2 s msg ->YsS s bs tx msg fence first ->YbC s log ->YfS s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->Yf2 chosen s ->Yfv dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ycp z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf2 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yet s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yoa s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YiiE s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yy9 s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Ywh start s lower M(Qaw.Yab _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(Yihq tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin(conj Gh(Yow _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target(proj1 Journal) (fun b len H=>or_introl H) (fun en mid=>Yihp tag input ctxt s0 k lower s en mid ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub U Pair(proj1 Work)Fr Gap Incl Room))as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End QccY.
Module QccZ.
Import QfE Qcbf Qkf QcZn QsC QrY Qb9 Qcbv Qjg QdU QJN Qat Qja Qd5 QaF QbR QbI Qah QaE Qqe QQ QbF Qac Qai QJ QeG Ql6 Qcbw Qcbx Qcbg QlL QJx Qgz QwJ QfL QeK QN QG Qaw QcJt QbVR Qx1 Qd2 QaU QccI QccJ QcZk Qk9 QlO QcF QaC Qdw QbS QeY.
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
Import QaC QdU QeY Qat QT Qja Qd5 Qan QaF Qao QbI Qah QaE QfJ QdI QQ QbO Qac Qai QJ Qab QeG QcUs QcKj Qgz QwJ QfL QcUm QcV6 QcUp QcL0 QeK QN SiteTracker QG Qay QaT Qcu.
Import QcV9 QccU QccV Ql6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yiit op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->(op=244 \/op=250) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ys2 s msg ->YsS s bs tx msg fence first ->YbC s log ->YfS s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->Yf2 chosen s ->Yfv dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ycp z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf2 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yet s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yoa s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YiiE s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yy9 s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Ywh start s lower M(Qaw.Yab _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(Yihr tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin(conj Gh(Yow _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2)as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End QccZ.
Module Qcca.
Import Qcbv Qb3 QjQ Qjg Qjr QdU QJN Qat Qja Qd5 QaF QbR Qah QaE Qqe QQ QbF Qac Qai QJ QeG Ql6 Qcbw Qcbx Qcbg QlL QJx Qgz QwJ QfL Qud QeK QN Qdm QG QcJt QbVR Qcp Qx1 Qd2 QaU QccI QccJ QcZk Qk9 QlO QcF QaC Qdw QbS QeY.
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
Import QaC QdU Qb3 QeY Qat QT Qja Qd5 Qan QaF Qao Qah QaE QfJ QdI QQ QbO Qac Qai QJ Qab Qaj QeG QcUs QcKj Qgz QwJ QfL QcUm Qud QcV6 QcUp QcL0 QeK QN SiteTracker QG Qay QaT Qcu.
Import QcV9 QccU QccV Ql6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yiiu input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaw s ->YcD bs tx msg fence first s ev ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ys2 s msg ->YsS s bs tx msg fence first ->YbC s log ->YfS s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->Yf2 chosen s ->Yfv dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->forall h z r,reached Yz s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ya6 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf2 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yet s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup L)Handles))). }
destruct(Links bs tx Bs Ts)as(Fields&Linked&_).
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj(proj2(proj2(proj1 Handles)))(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yoa s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YiiE s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
set(wide:=fun p len=>owns p len \/O p len).
pose proof(YiM s bs tx msg fence first owns O(proj1(proj1 Gs))(proj1 Seed))as Wide.
assert(Sh:Inv h).
{ refine(YAh s h bs pl rows n bo arr tx log buf msg fence first ws kb O Before After _ Seed).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s h E(conj(conj Wide(proj2(proj1 Gs)))Links))as WideH.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
destruct(YiiC input ctxt s0 k kb ws O cell dir floor packet stop wide s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Work Site U Pair Before After Ms Fetch B Target Order Floor Cut Init Journal Startup Under Nib Sp Pl Bounds ltac:(lia)Room(fun p len H=>or_introl(Sub p len H))(fun p len H=>or_intror H)Log(proj1 Seed)ltac:(intros p size Rel;right;exists ev,rec;split;[now left|exact Rel])h z r At E Sh WideH(Yow _ _ _ _ s h E(YP9 s dir(w2n arr+128) (w2n tx)sel O(fun p len H=>or_introl H)Rs)) (YiC s h ev rec(f_equal(@Yx _)E)Startup)Body Flow ltac:(lia))as(((T&Cat) &Names) &St).
exact(conj(conj(conj(YdZ z bs tx msg fence first wide owns(fun p len H=>or_introl H)T)Cat)Names)St).
Qed.
End Qcca.
Module Qccb.
Import Qcc0 Qaw Qcby QbU0 QbO2 QcJt QbVR Qcp QccF Qx1 Qd2 QaU QccI QccJ QccR QcZk Qk9 QlO QcF QaC Qdw QbS QeY.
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
Import QaC Qhr QFe QLn Qfk Qyx QbhK QdU Qb3 QeY QbVI QFt QbFO Qr2 Qih Qat QZ QT Qja QCD Qfb Qd5 Qan QaF Qao Qah QyX QyM QaE QfJ QdI QQ QbO Qac Qji Qai Qaq QJ Qeq Qab Qaj QcKm QeG QcUs QTX QcKi QcKj QcKX Qgz QwJ QfL QcUm Qud QcV6 QcUp QcL0 QY QN SiteTracker QG Qay Qbx QaT Qcu.
Import QcTR QcV9 QccS QccU QccV Ql6 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yiiv input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaw s ->YcD bs tx msg fence first s ev ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->Yf2 chosen s ->Yfv dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->forall h z r,reached Yz s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ya6 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf2 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yet s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
assert(Early:w2n(YD bs)+64<=w2n arr+128)by lia.
pose proof X as(St&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yiip s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
set(Ix0:=fun u=>Yjh u bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G u/\R u).
enough(Rules: (forall site f args x body ls rt v y, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->Ix0 x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Ix0 y/\ (Ya6 x ev rec ->Ya6 y ev rec)) /\Ix0 h).
{ destruct Rules as(Writers&Entry).
destruct(Yiig h z ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns sel Sub Room Bounds Early Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yaa _ _ _ _ Lex)) (fun site f args x body ls rt v y Choice Lex Here Pre En RunY EndY=>proj1(Writers site f args x body ls rt v y Choice Lex Here Pre En RunY EndY))Entry Body Flow ltac:(lia))as(Post&Stack).
split;[exact(proj1(proj2 Post))|].
refine(Stack rec(YiC s h ev rec(f_equal(@Yx _)E) (proj1 St))ltac:(lia)ltac:(lia)_).
intros site f args x body ls rt v y Choice Lex Here Pre Live En RunY EndY.
assert(Case:f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct Choice as[<-|[<-|[<-|[<-|[]]]]];auto. }
exact(proj2(Writers site f args x body ls rt v y Case Lex Here Pre En RunY EndY)Live). }
split.
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Rx&ReadX)En RunY EndY.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcT s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[|].
2:{ intro Live;destruct(proj1(Yhyl h bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Ch)x site args Lex Here)as(_&_&c&d&Tables).
exact(Yfwc x y bs pl rows n bo arr tx log builder msg fence first ev rec c d args body ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))Fr Live Tables(All site x(Yaa _ _ _ _ Lex))Order En RunY). }
exact(Yiih h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item sel owns site args body ls rt v cell dir floor packet stop Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY(fun p len O=>Sub p len(or_introl O))Incl Early Bounds Rx ReadX).
- pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi1m h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yii s h bs addr E Read)Ch(YoJ s h ws bs E Placed)PW Lex Here En)as(-> &_&Cx&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
refine(YiiI input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec D M(Yab _ _ _ D)Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Bs ltac:(change(w2n bs<=scratchStart);lia)Fr(Yra x c ev rec eq_refl Live)_ Cx Ready Arg RunY EndY).
destruct Cx as(_&_&_&height&os&fs&wm&Rm&_).
exists height,os,fs,wm;exact Rm. }
assert(Take:Yjh y bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yqr c y/\ G y/\R y/\ forall base len watch,sel base len ->w2n(YD bs)+64<=w2n base ->YA base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(Yiin(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel Sub Incl Room Bounds Buffer ltac:(lia)WS(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx) (Yow _ _ _ _ x c eq_refl ReadX)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YAh x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2P s bs pl rows n bo arr tx log builder msg fence first Gd/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:Ygg h tx).
{ apply(proj2(YgP s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6p h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcW s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YC7 s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YAj h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdY s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya3 h h bs tx msg fence first eq_refl)|].
destruct(YfD bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YmJ bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcS s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yme s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2R input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi1v h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(Yiid input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v cell dir floor packet stop owns D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre(fun p len O=>Sub p len(or_introl O))Bounds Under Nib Sp Pl ltac:(lia)Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Incl Rx ReadX)as(RegY&KeepStack).
exact(conj RegY(KeepStack rec)). }
destruct(YiTF input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yii s h bs addr E Read)Ch(YoJ s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
destruct Pre as(_&it&address&inner& (_&Cx) &_).
refine(YiiK input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws it kb ev rec D M(Yab _ _ _ D)Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Bs ltac:(change(w2n bs<=scratchStart);lia)Fr(Yra x c ev rec eq_refl Live)Arg(All site x(Yaa _ _ _ _ Lex))Order(YcT x c ws it kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Ready(proj2(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx))RunY EndY). }
assert(Take:Yjh y bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yqr c y/\ G y/\R y/\ forall base len watch,sel base len ->w2n(YD bs)+64<=w2n base ->YA base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(Yiin YfU input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel Sub Incl Room Bounds Buffer ltac:(lia)WS(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx) (Yow _ _ _ _ x c eq_refl ReadX)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yaa _ _ _ _ Lex))))))RunY Cut _).
exact(YAh x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|exact(conj Gh(Yow _ _ _ _ s h E Rs))].
refine(YAh s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
End Qccb.
Module Qccc.
Import Qaj QaT QaC QKH.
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
Import QkO QYy QbIV QT Qa2 Qao QbO4 QaE QaU Qkt Qtp QcJe QdI QQ Qa9 QfH Qac QdH Qaq QJ QeG QcUJ QcUK Qb5T QN SiteTracker QKH Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5c=true.
Proof. vm_compute;reflexivity. Qed.
Import QrL QlO QcUG QcZm QcZk QcXA Qk9 Qat QcF Qcu Qdw QbS Qae Qab.
Theorem Yiiw {F}(h t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=F)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor -> (forall p len,sel p len ->owns p len) ->w2n(YD bs)+64<=w2n arr+128 ->G h ->Read h ->let P:=fun x=>YiSN x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yt4 bs tx msg cache ->P h ->mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->P x ->G x ->Read x ->G z) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->qbb h ev rec t/\G t.
Proof.
intros builder G Read Sub Room Bounds Incl Early Gh Rh P Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 F,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0K bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YN2 dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
set(J:=fun x=>P x/\G x/\Read x \/G t).
  set(I:=fun x:state 64 F=>forall z:state 64 F,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->J z).
assert(Close:forall x,mapped x ->J x ->I x).
{ intros x Mx[(Prior&Rx&C)|Result]z E D B;[left|now right].
destruct(Older x z Mx D B ltac:(intros;now rewrite(f_equal snd E:globals z=globals x))ltac:(intros;now rewrite(f_equal fst E:memory z=memory x))Rx)as(Rz&Cz).
split;[|exact(conj Rz(Cz C))].
refine(YiSP x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x). }
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);destruct(End t eq_refl eq_refl eq_refl)as[(R&Result&_)|Result];exact(conj Stack Result). }
refine(Yhxw I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(Close h M(or_introl(conj Init(conj Gh Rh))))Q Run Good).
- intros x z E D B H u Eq Dom Byte;exact(H u(eq_trans Eq E)(eq_trans Dom D)(eq_trans Byte B)).
- intros site f args Stack Here x body ls rt r z At(Bank&Previous)En Body Flow.
split;[exact(YXn _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
apply(Close z(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior&Rx&C)|Result];[left|now right].
destruct(YEu _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Older x z(path_mapped _ _ _ _ M At)Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))LowW Rx)as(Rz&Cz).
split;[|exact(conj Rz(Cz C))].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiSP x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbL _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCi f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbL key 7 f((proj1(forallb_forall _ _))Check f(YCi f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank Previous Keys Words.
apply(Close z(YI _ _ _ _ Body(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior&Rx&Cov)|Result];[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDn h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
refine(YiSK G h t x z ev rec site args body ls rt o v _ _ M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body(Get x z site args body ls rt v At Here En Body Prior Rx Cov)).
- intros u w;apply(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns).
- intros stmt u w res Check Mu Fr0 St Action Flow0 R.
destruct(Yt1 stmt u w ev rec 5 res Check Mu Fr0 St Action Flow0)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Action)as(D&_&B&_).
exact(proj1(Older u w Mu D B(fun k I=>K k(in_or_app _ _ _(or_intror I)))W R)). }
left;destruct(YiSO h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
split;[exact Data|].
exact(Yif3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds sel Incl h x z ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Early ltac:(intros ->;discriminate Test)Bank Rx Cov).
Qed.
End Qccc.
Module Qccd.
Import Qaq QaT QaC.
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
Import QYy QbhK QbNl QbNx Qih QZ QT QaF Qao QdL QQ Qa9 Qai QJ Qb0 QeG QcUJ QY QN Qau SiteTracker QG Qay Qbx.
Import QbZn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QccP Ql6 Qk9 QcZk Qdw QcF Qcu QbS Qat Qfk Qab.
Theorem Yiix input ctxt s0 k lower sys h bs pl rows n bo arr tx log buf msg fence first ev kb ws cache prior kbuf address lo items addr base cm cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let P:=fun x=>YiSN x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->88<=w2n ws ->lower<=clock(snd(evaluate(Yz,sys))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word addr ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->Yt4 bs tx msg cache ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->Yf2 sel h ->P h ->forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->P x ->G x ->Yfv dir(w2n arr+128) (w2n tx)sel x ->G z.
Proof.
intros builder G P D start Sys At U Pair Work WS Low Cut Safe Ptr Cell M Ev Fr Kb Fit All Order Loc Early Bounds Room Sub Incl Clear(_& (_&Ch) &_)x z site args body ls rt v Lex Here En Body(_&Pl&_&Read&_)Rx Covered.
pose proof(proj2(Yfw4 h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold YlG;intros;exact Logic.I)Lex Here))as ->.
pose proof(YgT0 h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YfwR x addr args body ls rt(Yda _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Hit.
destruct(Yp8 x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
refine(Yiim input ctxt s0 k lower sys c z bs pl rows n bo arr tx log buf msg fence first kb addr ws cache v cell dir floor packet stop owns sel D(All _ _ Hit)Early Bounds Room Low Sys(reached_trans _ _ _ _ _ _ At Hit)U Pair Work WS Prefix Place Loc Order(Yii x c bs addr eq_refl Read)Arg Sub(Yow _ _ _ _ x c eq_refl Covered)_ Incl(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)Body Cut).
intros w q L;destruct(live_cache_unique c ws cache w q(proj1 Prefix)L)as(-> & ->).
exact(Clear ws cache(proj1 Ch)).
Qed.
End Qccd.
Module Qcce.
Import QaU QaT QaC.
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
Import QLn QYy QbhK QdU QFt Qr2 QZ QT Qag Qja Qsd QcJr Qd5 QaF Qao QbI Qah Qa8 QyX QyM QaE Qkt Qtp QdI QQ Qac Qai Qdh QJ Qab Qaj QeG QcL3 QTX QY QN Qau QG Qay Qbx Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qgz QYA Qccc Qccd Ql6 Qk9 QcUJ QcZk Qdw QcF QbS Qat QYy Qjg.
Theorem Yiiy input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l a b cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->Yaw s ->YcD bs tx msg fence first s ev ->w2n(YD bs)+64<=w2n log ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,sel p len ->owns p len) ->Yf2 sel s ->Yfv dir(w2n arr+128) (w2n tx)sel s ->forall g y r,reached Yz s(Yh guestFn_op_sload)g ->Yl g=Yl s ->evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yah r ->G g ->qbb g ev rec y/\G y.
Proof.
intros builder G D start Site Fetch Run X Fr Gap L U P Time Buf(Owner&_&_&address&lo&prior&_&State&Fl&_)Links Target Buffer Bounds Room Sub Incl Clear Cover g y r Hit E Act Flow Init.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Early:w2n(YD bs)+64<=w2n arr+128)by lia.
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior State Fl)as(items&Rows&_).
destruct(Yi2Y input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&cache&WS&Work&Floor&Loc&Placed&Prefix&_).
assert(Pl:Yo1 s ws cache kb bs pl rows n bo arr tx log builder msg fence first)by exact(conj Placed Prefix).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yhyg input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yhyf input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u R.
destruct(YkZ input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:Ygg s tx)by(split;apply Marks;cbn;tauto).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YnF s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YhE s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
assert(Pg:YiSN g bs pl rows n bo arr tx log builder msg fence first ws cache kb first(n2w 0)address lo items addr hp).
{ refine(conj(YcW s g bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After E Rows) (conj(Yp8 s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl) (conj(proj2(YgP s g tx msg E)Re)(conj(Yii s g bs addr E Read)_)))).
exists hp;split;[change(Yn(Yl g)hp);now rewrite E|lia]. }
refine(Yiiw g y bs pl rows n bo arr tx log buf msg fence first ev rec kb a b r ws cache first(n2w 0)address lo items addr hp cell dir floor packet stop owns sel Sub Room Bounds Incl Early Init(Yow _ _ _ _ s g E Cover)ltac:(lia)ltac:(lia)Before Buffer After Loc Pg Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg _ Q Act Flow).
refine(Yiix input ctxt s0 k lower s g bs pl rows n bo arr tx log buf msg fence first ev kb ws cache first(n2w 0)address lo items addr hp cm cell dir floor packet stop owns sel D Site Hit U P Work WS ltac:(lia)_ Safe _ _ Mg(proj1(proj1(proj1(proj1 Q))))Fr Kg _ Sg Order Loc Early Bounds Room Sub Incl(YiYU sel s g E Clear)Pg).
- rewrite Run;exact Time.
- change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
- change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
- change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qcce.
Module Qccf.
Import QT.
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
Import QdU Q6E QFk QbZ Qan Qao QSf QFv Qah Qgy QfJ QQ QbO Qbd Qac QyU QT5 Q0p Qai QJ QSI QTt QY QN QkG Q15 QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcZu QcZv Q1G Qx1 QaC QbS Qat QcF Qcu Qd2 QcZk QlO QKH Qay QeY QaU Qdw Qab QbZ.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem Yiiz input ctxt s0 k lower(h t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YgM start(Yh guestFn_op_selfbalance)h ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->YaB h ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->G h ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YaB t ev rec/\G t.
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 _ h h t ev cm target r(fun x=>YaB x ev rec/\G x) (reached_root _ _)Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(YaB(Yl y)ev rec);now rewrite Eq.
+exact(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x y Eq Rx).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YWl x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y3V stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&H&_&Max&_).
refine(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp Mx Own Room Dom Bt H _ _ Rx).
*intros i I;apply Keys;apply in_or_app;now right.
*intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YFy ev bs pl rows n bo arr tx log builder msg fence first h en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YJZ input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YtR en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMm en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKD en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(O:YgM start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
destruct(Ymg bs tx msg fence first h en target Pass Key)as[Sep|Created].
+refine(YifE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg _(proj1(proj2 Q))(proj2(proj2 Q))).
intros call dst R L Slot.
exact(YifG call bs pl rows n bo arr tx log builder msg fence first dst target(Yet call bs tx msg fence first _ owns R(fun p len H=>Cover p len(or_introl H)))L GapKey Slot Sep).
+exact(YifI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg Created(proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qccf.
Module Qccg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QYV Qbaa QbI0 QrA Qat QfK QZ QU Qaw QcT QbI Qah Qql QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qca2 Qca1 Qbl QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\read_watch h bs tx msg fence first addr t \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\read_watch h bs tx msg fence first addr u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Lim Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgU4 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(watch_operand h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(Qca2.watch_frame h bs tx msg fence first addr l3 t F3(Qca2.watch_stack h bs tx msg fence first addr Yfj u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf W3)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(Qca2.watch_stack h bs tx msg fence first addr Yfj u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I W3)as W4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
destruct W4 as(Prev&owns&R&Tr).
destruct(YifU u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(Post&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End Qccg.
Module Qcch.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QYV Q8K QbWS QqN QrA QfK QZ QT QmF QiP QbIC Qaa QbI QzK QaU QfJ Qbm QsP QQ QbF Qfd Qir QxQ Qac Qaq QJ QbD Qaj Qca2 QSI QN QkG Qds QG QdY Qae Qak Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->read_watch o bs tx msg fence first addr t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Lim W;refine(watch_forward o bs tx msg fence first addr x t _(Low addr Lim)W).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(YtW x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
Qed.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Lim:w2n addr+8<=scratchStart.
Definition history_copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma history_buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yi ->history_copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->history_copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfeu x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yjm x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold Ynv in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YY5 z ev rec addr _ Lim(proj1(proj1 Jz)) (eq_trans(Low addr Lim)(proj2(proj2 Cell)))).
Qed.
Lemma history_copy_end(x z:state 64 F)r:mapped x ->history_copy_end_inv x -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->history_copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=history_copy_end_inv).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yed s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(history_buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At)) (conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Yt5 y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ys7 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y3V copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1(YWl y ev rec addr Fr Gap(proj1(proj1 I))Lim))K R Lf).
Qed.
End Window.
End Qcch.
Module Qcci.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr QbYV Qc20 Qb3 Qat QT QU QbI3 Qan Qah QSv QRR Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab Qca2 Qca3 Q4w QY QaL QN QG Qay Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n(YD bs)+64<=w2n addr ->read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Hi Fit Run origin addr Above Watch.
assert(Mode:Yec ex bs tx target)by(left;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLw true ex en tx target eq_refl A)(YEO ex en bs target eq_refl B)). }
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhO5(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target(or_introl(or_intror(conj Hi Fit)))Kaddr(conj RMen(conj(YjB ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya3 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End Qcci.
Module Qccj.
Import Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QXJ QbI5 QPE QbI0 Qat QfK QU Qoo Qaw Qan Qao QcT Qah Qql QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai Qcp QJ Qab QY QN QG QKH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu QrL Qar Qae.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma account_frame s t:Yl t=Yl s ->Ready s ->Ready t.
Proof.
intros Same(A&St);split.
- exact(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t Same A).
- exact(YiC s t ev rec(f_equal(@Yx _)Same)St).
Qed.
Lemma Yij0(s t:S):mapped s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ya6 t ev rec ->Ready s ->Ready t.
Proof.
intros M D B Keys W St((Reg&Links&Covered) &_).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
destruct(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t hp M Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))(conj Reg Links))as(Rt&Lt).
split;[split;[exact Rt|split;[exact Lt|]]|exact St].
pose proof Covered as(h&parts&records&zones&ix&P&Frozen&Areas).
assert(h=hp)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P).
subst h.
refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp hp parts records zones ix Covered Frozen M Ptr _(N.le_refl _)D B _ _ _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros b len Pick a C;apply W.
destruct(Areas b len Pick)as(_&_&End).
unfold YA in C;clear -C End TL MF Fst Limit Max;lia.
Qed.
Lemma Yij1 stmt s t fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow Init.
destruct(Yt1 stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Yij0 s t M D B(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))W St Init).
Qed.
Lemma account_operand s t:mapped s ->YlP s t ->Ya6 t ev rec ->Ready s ->Ready t.
Proof.
intros M(G&D&B&W);apply(Yij0 s t M D B);[intros;now rewrite G|exact W].
Qed.
Theorem Yij2 input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qat.builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (forall en z v aa ak,reached fb h(YB8 ext)en ->reached QG.entry_call start(YB8 ext)en ->lower<=clock z ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z) ->Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(account_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(account_frame l1 t F1)].
pose proof(account_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(account_frame l2 l1 F2).
pose proof(account_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(account_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(account_frame l3 l2 F3)].
pose proof(account_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yij1 chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(Yij1 chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxW u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "c")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Ready u5).
{ split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(Yiey bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 Rows4)). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(account_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(account_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Yij1 T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf(account_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qccj.
Module Qcck.
Import Qcp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QYV Qbaa QbI0 QrA Qat QfK QZ QU Qaw QcT QbI Qah Qql QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qbl QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccj QlO Qk9 QcZi QcF Qcu.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem Yij3 input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgU4 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec l3 t F3(Yij1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Yfj u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(Yij1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Yfj u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(Yiey bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 W4)).
Qed.
End Account.
End Qcck.
Module Qccl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QT QmF QiP QbI QzK QfJ QQ QbF Qir QJ QN Qds QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccj Qcp Qew Qag QbW QlO Qk9 QcZi QcF Qcu.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yij4(start x t o:S)root stack tail l(builder:Qat.builder_region)a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ready x ->Ready t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros W;refine(Yij0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be _ Low(proj1 Sz)W).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yap(strlit "bal_accounts")YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Account.
End Qccl.
Module Qccm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QYV Q8K QbWS QqN QrA QfK QZ QT QmF QbIC Qaa QbI QaU QfJ Qbm QsP QQ QbF Qfd Qac Qaq QJ QbD Qaj QN QkG QG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import HostMemory.
Import Qccj Qcp SiteTracker Qdu QbD.
Import QlO Qk9 QcZi QcF Qcu.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma Yij5(x z:S)args p ls rt r:mapped x ->copy_end_ready x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfeu x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yjm x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold Ynv in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Yij0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x z Mx D B ltac:(intros;now rewrite G)Low(proj1(proj1(proj1 Jz)))Cell).
Qed.
Lemma Yij6(x z:S)r:mapped x ->copy_end_ready x -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yed s t ev E Fp)(Yij0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t Ms D H ltac:(intros;now rewrite(f_equal snd E:globals t=globals s))ltac:(intros;now rewrite(f_equal fst E:memory t=memory s)) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yx y=Yx u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YI _ _ _ _ Body Mu)|split;[|auto]].
exact(Yij5 u y args p ls rt o Mu(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaZ r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(Yu9 copy_guard x Lift Shift Allow Calls M copy_guard Check x o t(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Yt5 y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ys7 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Yij1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qccm.
Module Qccn.
Import Qca6 QWe Qcci Qcr Qdw Qa9 Qay Qx1 QbW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QU Qan Qaa Qao Qah QQ QbO QbF Qac Qai Qcp QJ Qab QN QkG QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu Qae.
Import QhF Qa2 QaC QbS Qd2 QjA Qan Qah QT.
Local Abbreviation getter:=(Yh guestFn_ext_code_of).
Example external_index_key:call_global_check(Yaf false) (enabled(YGl(Yaf false)))getter=true.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Theorem Yij7 input ctxt s0 k lower h root stack tail l aa ak en z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YgM start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached QG.entry_call start getter en ->lower<=clock z ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early O Room Sub Site Time Ben Kaddr Body((Reg&Links&Covered) &St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N&Ien&_&Ix&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YifX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en z v lower _ D O U P Time Nib Sponge Pl Early Kaddr Hi Fit Body(conj Reg Links))as(Rz&Lz).
destruct Ix as(RM&Cache&Idx).
pose proof(proj1 Order)as Above.
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp&parts&records&zones&ix&Ptr&Frozen&Areas).
pose proof(proj1 Reg)as(h0&os&fs&wm&H&_&Max&_).
assert(h0=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(YhV getter en z(w2n hp)v(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&End&Grow&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+destruct Frozen as(_& (_&Name&_) &_).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? &_& (_&NameZ&_) &_).
now rewrite Name,NameZ.
+exact(YbP _ _(YnB _)_ external_index_key en z _(proj1 M)Body).
+intros b len Pick a C.
destruct(Areas b len Pick)as(Own&Low&_).
pose proof C as(LowA&_).
refine(proj1(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first _ D Site U P Time ltac:(lia)RM Cache Idx Order Kaddr Hi Fit Body en a ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1 Reg)|split;[lia|exists b,len;auto]]].
- pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first _ D Site U P Time ltac:(lia)N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qccn.
Module Qcco.
Import Qx1 QbW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qjr Qat QU Qan Qaa Qao Qah Qgy QQ QbO QbF Qac Qai Qcp QJ Qab Q4w QN QkG QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu Qae.
Import QcZu QSf QhF Qa2 QaC QbS Qd2 QjA Qan Qah QT.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example getter_index_key:call_global_check(Yaf false) (enabled(YGl(Yaf false)))getter=true.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Theorem Yij8 input ctxt s0 k lower h root stack tail l aa ak en z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n bs<=w2n arr+128 ->YgM start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached QG.entry_call start getter en ->lower<=clock z ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Base O Room Sub Site Time Ben Kaddr Body((Reg&Links&Covered) &St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N&Ien&_&Ix&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YifF getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v _ D U P Nib Sponge Pl Floor Arr O Site Body Time Room Sub Kaddr Hi Fit Reg Links)as(Rz&Lz).
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp&parts&records&zones&ix&Ptr&Frozen&Areas).
pose proof(proj1 Reg)as(h0&os&fs&wm&H&_&Max&_).
assert(h0=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(YfXt en z(w2n hp)v(proj1 M) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&End&Grow&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+destruct Frozen as(_& (_&Name&_) &_).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? &_& (_&NameZ&_) &_).
now rewrite Name,NameZ.
+exact(YbP _ _(YnB _)_ getter_index_key en z _(proj1 M)Body).
+intros b len Pick a C.
destruct(Areas b len Pick)as(Own&Low&_).
apply(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first D Site U P Body Time ltac:(lia)_(or_introl(or_intror(conj Hi Fit)))Kaddr Ix owns(proj1 Reg)a).
split;[destruct C;lia|exists b,len;auto].
- assert(Key:Yec en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygl en bs tx _(proj2(proj2 Ix))Key)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first sp D Site U P Body Time N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))ltac:(lia)_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qcco.
Module Qccp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QYV QbIB QbT1 QbT6 QbT7 Q8K QbYp Qat QZ QT QU QkL Qoo QiP QWe Qan Qaa QbI Qah QaU QfJ Qkt Q1l QQ QbO Qa9 QbF Qac Qai Qaq QJ Qaj Qbl QY QN QG QdY Qay Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qcck Qccl Qccm Qcp Qat Qccn QWe Qdw Qa9 Qay Qx1 Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QU QkL Qoo Qan Qaa Qao Qah QaU QQ QbO QbF Qac Qai Qcp QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu.
Import QaC QbS Qd2 QjA Qan Qah QT Qcco Qccj.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Theorem Yij9 input ctxt s0 k lower h root stack tail l aa ak fb z0 r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YgM start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->fb=Yh guestFn_op_extcodecopy ->Yem h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z0) ->Yah r ->lower<=clock z0 ->Ready h ->Ready z0.
Proof.
intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room input ctxt s0 k Yun h z0 r lower root stack tail l builder aa ak D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(Yij4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgQt input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi34 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YAU fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec y en Frame WatchY)as WatchEn.
assert(O:YgM start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(Yij7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub CodeSite ltac:(lia)Ben Kaddr Body WatchEn)as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9l h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl(YgDS h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(Yij6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room h root stack tail l N u fin r(path_mapped _ _ _ _ Mh Next) (conj(YjV z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec z u eq_refl WatchZ)))Span Tail Good)as(_&_&Field).
exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End Qccp.
Module Qccq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QYV QbIB QbT1 QbT6 QbT7 Q8K QbYp Qat QZ QT QU QkL Qoo QiP QWe Qan Qaa QbI Qah QaU QfJ QsP Qkt Q1l QQ QbO Qa9 QbF Qac Qai Qaq QJ Qaj Qca2 Qccg Qcch Qcci QSI Qbl QY QN QG QdY Qay Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->Yem h ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YD bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Above Lim Init Run Good Low.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(history_copy_charge input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Lim Init Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(YY5 t ev rec addr _ Lim(proj1(proj1(proj1(proj2(proj1 Done)))))(proj1(proj2 Done)))). }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(history_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Lim WatchX)as WatchY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgQt input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi34 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YAU fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(Qca2.watch_frame h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
pose proof(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body h addr Above WatchEn)as WatchZ.
pose proof(YY5 z ev rec addr _ Lim(proj1(proj1 Jz)) (proj1 WatchZ))as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9l h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(YgDS h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(history_copy_end h root stack ev rec tail l bs tx msg fence first addr N Lim u fin r(path_mapped _ _ _ _ Mh Next) (conj(YjV z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(YjV fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last) (cellP_data fin t ev rec addr _(f_equal(@Yx _) (eq_trans F Ft))Field)).
Qed.
End Qccq.
Module Qccr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjr Qb3 QbT0 Qfb Qd5 Qan QaF Qah QsP QdI QQ QbO QbF Qbd Qe8 Qac Qai QJ Qca2 QSI QTt QeK QY QN QJV QG QWe Qcci Qay Qa9 Qaa Qad.
Import BBCopy QaG Qab QbI Qccq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yem s) ->Yad s ev ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yal bs tx ->forall addr,w2n(YD bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch s bs tx msg fence first addr s ->memory t addr=memory s addr.
Proof.
intros D start Kind Copy Buf At U V Floor N X0 R0 Ix L Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
intros Order addr Above Lim Watch.
destruct(YWl s ev rec addr Fr Gap St Lim)as(_&Hand&_).
assert(Byte:List.In op YB2)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
refine(YXh Yz s s t ev rec op addr Byte(reached_root _ _)Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Site Eq Run Good.
pose proof(QY.reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Call Run)as Ty0.
assert(Ty:lower<=clock y)by lia.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(Init:read_watch h bs tx msg fence first addr h).
{ destruct Watch as(_&owns&Rw&Tr).
split;[reflexivity|exists owns;exact(conj(Ya3 s h bs tx msg fence first Eq owns Rw)Tr)]. }
destruct Kind as[Kind| ->].
2:{ pose proof(Copy eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YE(Yl s)child);rewrite<-Eq;exact A. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
exact(proj2(history_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Visit Rh Order BufH Bh Floor U V Above Lim Init Run Good Ty)). }
assert(I:rj_inv h ev rec tail l bs tx msg fence first y).
{ destruct Kind as[->|[->| ->]].
*exact(Yfdu input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfdt input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfeP input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
}
refine(YY5 y ev rec addr _ Lim(proj1(proj1 I))_).
transitivity(memory h addr);[|exact(f_equal(fun x=>memory x addr)Eq)].
destruct Kind as[->|[->| ->]].
- refine(proj1(history_account_tail input ctxt s0 k _ YCb Ykl false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D op_balance_shape(proj1 account_tails_checked)Yzw Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ Qjr.hash_tail Ykl false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D op_extcodehash_shape(proj2 account_tails_checked)Yzw Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ size_tail YBa true h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit Lim Init Bh Floor U V Run Good Ty _)).
intros _ en z v aa ak Hit TimeZ Ben Kaddr Body We.
destruct Ben as(_&Ien&_& (RM&Cache&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
+pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D Hit U V TimeZ Floor N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
+exact(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D Hit U V TimeZ Floor RM Cache Idx Order Kaddr Hi Fit Body h addr Above We).
Qed.
End Qccr.
Module QuY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QgG Qe5 QcM QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaI QjO QaA Qb9 QJ QN Qap QrF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QY Qd7 QhE QbZ Qao QG.
Definition YxG {F}(Live:state 64 F->Prop)(s a b:state 64 F)lower:=exists pre pc,let y:=Ykr(dec_clock pre)b pc in Qbr.driver_prefix s pre/\live_history Live s pre/\ Yan Yaq pre=true/\evaluate(YR,dec_clock pre)=(None,y) /\ Yan Yaq y=true/\lower<clock y/\ a=Ybg(YaX(dec_clock pre))pc/\ eval(dec_clock pre)(Ybb(strlit "ev")0)=Some pc/\ forall j,~YbE(dec_clock pre)y j.
Lemma YijA(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8)byte precondition:reached QG.entry_call start driver head -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x) ->dispatch_ready byte precondition start(lower+1) ->YxG Live head a b lower ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->List.In(w2n op)YfP ->evaluate(Yz,a)=(None,b) ->w2n op=byte ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec.
Proof.
intros Root Heads Ready(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Writer Body Byte ev rec Ex Fr Gap.
set(y:=Ykr(dec_clock x)b pc)in*.
destruct(YaD YF YR(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
refine(Ready head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)N1 N2 _ NK Pc(reached_trans _ _ _ _ _ _ Root Site)Body eq_refl Fetch Byte ev rec Ex Fr Gap).
intros[I _];contradiction.
Qed.
End QuY.
Module Qccs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfR QU QaF FrameIterationWork QQ QaI Qac Qb9 QJ QcF QjV QN Qae Qbs Qcu.
Import Qbr Qb8 QaR Qa5 QbU QjO QaB Qcp Qaf Qab Qad Qao QhE QlO Qcs Qfo QuS Qok Qar Qa7 QlA Qdr Qau QbW Qk9 QuY QcTS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 F=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yn x hp ->w2n hp<=w2n Yy -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&_&T&Fm&M&End&_).
unfold Yn in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yn(Yl x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(YuO a x h dir parts records zones(eq_sym E)Dir)|].
change(Y63(Yl x)h dir parts records zones(w2n tx) /\ FLOOKUP(globals(Yl x))(Yaf false)=Some(ValWord(Yq index)) /\ YaC(Yl x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbr.driver_prefix s x ->live_history L s x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygs x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya6(Yl y0)ev rec);now rewrite E]]]]. }
destruct(Ye8 _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiQ6 driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdR L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcU(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcU(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (Yow dir(w2n arr+128) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybg(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YTW a out Body)as(op&Fetch).
assert(Origin:YdR L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(Ykr(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(Ye5 a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGE a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(Yow dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YxG L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Ykr(dec_clock pre)out pc)out eq_refl Next) (Yow dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)).
Qed.
  Theorem history_reads_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->YiYY L s dir(w2n tx)lower(w2n arr+128)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)as(hp&_&_&_&_&H&Cap&_&Words).
destruct Bound as(h&ps&rs&zs&ix&Ptr&Frozen&Cover).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower ->Limit s ->forall x,live_history L s x ->Yan Yaq x=true ->lower<clock x ->forall b len,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->forall p,YA b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YCj L s dir(w2n tx)lower(w2n arr+128)sel M Seed(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qccs.
Module Qcct.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaI Qac Qb9 QJ QcF QN Qae Qbs Qcu.
Import Qbr QaR Qa5 QY Qab Qad Qao QhE QlO Qfo Qar Qa7 Qdr Qau.
Import SourceSemantics.
Import HostMemory.
Import Qccs Qdw QZ6 QbVe QbVj Qg6 QG QgC Qag Qa8 Qaz0 QyM Qay Qbx QbEE Qgb Qk9 QuY.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 F=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n arr+128<=floor -> (forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->YH2(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n pl<=w2n arr+128 ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Yk0 op))as[Ar|Ar].
{ destruct(YgJR input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgJH start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgAk a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YLx input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k a b ev rec kb(YD bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[unfold YUK;lia|lia].
Qed.
End History.
End Qcct.
Module Qccu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaI Qac Qb9 QJ QcF QN Qae Qbs Qcu.
Import Qbr QaR Qa5 QY Qab Qad Qao QhE QlO Qcs Qfo Qar Qa7 Qdr Qau.
Import SourceSemantics.
Import HostMemory.
Import Qccs QZ6 Qg6 QG.
Import Qcct QcSM QgG Qe5 Qna BBCopy QiH Qai Qan QgA.
Import Qeb QcL5 QcL6 QbOb QbB6 QbR QbZ Qaw QbF QbI Qas Qcj Qk9 QuY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfP -> ~List.In(w2n op)YnS ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
  Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n arr+128 ->w2n arr+128<=floor ->YkM head lower L -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)YfP))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)YnS))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) & ((_&Full) &Floors&_) &_).
assert(Chain:YaI pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YNS(Yl a)ev rec l)by(rewrite Eq;exact(Yfz2 pre ev rec tail l Fr Inv)).
pose proof(Yi2d pre a ev msg rec l(f_equal(@memory 64 _)Eq) (Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YHi start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Yma start pre Yb7 lower M(Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y7 a)by(change(Y7(Yl a));now rewrite Eq).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YHa a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YNS a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2a start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ym8 a(w2n op)).
{ unfold Ym8.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YHi start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiMN input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qccu.
Module Qccv.
Import QaQ.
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
Import Qeb QfR Qe5 Qg6 Qat QU Qdw QbZ QaF FrameIterationWork Qa5 QaE QaR QaI QbF Qb9 Qcp QJ Qab Qfo Qccu QYX QlO QiH QhE QcJz QcS5 QcF QjV QY QN Qar Qau QG Qay Qae Qcu Qad.
Import Qk9 QeY QuY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Lemma history_journal_words a b:YZ a bs tx msg fence first sel ->Y6e bs arr tx msg fence first dir a ->w2n(YD bs)+64<=w2n arr+128 ->w2n log+YP<=w2n arr+128 -> (forall x,w2n arr+128<=w2n x ->w2n x+8<=w2n tx ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Max&Frozen&_&Span)Key End Words.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfP -> ~List.In(w2n op)YnS ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yet a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl) (YiNH a bs arr tx msg fence first dir sel(Yet a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound)Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x D(reached_trans _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End Qccv.
Module Qccw.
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
Import QdU Q6E QFk Qfb QbZ Qan QaF Qao QSf QFv Qah Qgy QfJ Qtj QQ QbO Qbd Qac QyU QT5 Q0p Qai QJ Qaj Q4w QSI QTt QY QaQ QN Qar QkG Q15 QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_selfbalance_cell input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->w2n YG<=w2n bs ->forall owns,YZ a bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->w2n addr+8<=scratchStart -> (exists p len,owns p len/\YA p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(YWl a ev rec addr Fr Gap St Top)as(Clear&Hand&LiveCell).
refine(YXh Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(YfD bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 Yz a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y3V stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y5N a h en ev(YPv a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFy ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YJZ input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YtR en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMm en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKD en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
pose proof(Yi5A a en bs tx msg fence first owns Tabs Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re addr(conj AddrLo Piece))as Kept.
exact(YY5 z ev rec addr _ Top Stack(eq_trans Kept(proj2(proj2 Q)))).
Qed.
End Qccw.
Module Qccx.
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
Import Qeb QfR Qe5 Qg6 QdU Qat QZ QU Qdw QbZ Qan QaF FrameIterationWork Qa5 QbR QaG Qnh QaR QaI QbF Qai Qb9 Qcp QJ Qab Qaj Qfo Qk9 Qccv Qccw QlO QiH QhE QTX Qk0 Qjp Qj1 QcF QjV QY QN Qar Qau QG Qa3 Qay Qae Qcu Qad.
Import QuY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfP -> ~List.In(w2n op)YnS ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\0<Ybk a ev 16) ->Yx a<>Yx s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall ev,YE head ev ->Ybk head ev 16=0) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\0<Ybk a ev 16).
{ intros ev Active;destruct(YeqX a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybk a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YE head ev)by(unfold YE;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybk,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yvx a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Missing].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuU head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yy)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P(reached_trans _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfD bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End Qccx.
Module Qccy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QbhA QZQ QFe Qjn Qb3 QbIP QbIQ QbTs QbFO QT Qja QCD QbZ FirstDirectRows QaF Qao Qah QyX QyM Qhq Qkt QdI QQ Qac Qai Q6B Qaq QJ Qab Qaj QeG Ql6 QccT QcK1 QcK3 QY QN Qar SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition history_load_reads(s:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec(sel:word 64->N->Prop):=let Pass:=fun x y=>history_buffer_reservations x y bs tx msg fence first sel in forall g,reached Yz s(Yh guestFn_op_sload)g ->Yl g=Yl s ->forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words x z bs tx msg fence first sel.
Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec(sel:word 64->N->Prop)bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->YaB sys ev rec ->YH ev ->Ydg sys bs pl rows n bo arr tx log builder msg fence first ev a b ->Ykj sys bs pl rows n bo arr tx log builder msg fence first ->Yf2 sel sys ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_reads sys lower bs tx msg fence first ev rec sel.
Proof.
intros D start Site U P Cut St Fr L Owner Disjoint Sizes.
intros h At E x z site args bd ls rt v Lex Call En Run _ _ _.
intros X RX base len watch Own Pick High Cell.
destruct(Sizes base len Pick)as(SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(h0&old&fresh&warm&Ptr&_&Bound&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YnF sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(YkZ input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YwT sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yda _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfU,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h YfU(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yaa _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
destruct(YkC input ctxt s0 k sys bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&item&Low&Work&_&_&_&Prefix&_).
pose proof(Disjoint ws item(proj1 Prefix)base len Pick)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
assert(PreH:YbQ(Yl h)ws item kb bs pl rows n bo arr tx log builder msg fence first)by(rewrite E;exact(YcT sys(Yl sys)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)).
pose proof(YfYX(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first PreH ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbIP.YfgB h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(Yhd x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
pose proof Order as(KeyLo&KeyHi).
refine(storage_read_word(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v Mx Rx' Skx Order ltac:(unfold YA in Cell;lia)_ _ Run).
- intros u Ru Gu Du Bu Wu.
pose proof(Ya3 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)as RT.
pose proof(YJB(set_locals ls(dec_clock x))u(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx' (N.le_refl 88)ltac:(change(216<=w2n bs);lia)Order Gu Du Bu(fun p _ _ H=>Wu p H)X RT)as RTu.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(YiM u bs tx msg fence first base_regions X Ru RTu)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(reached_trans _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(Yaa _ _ _ _ Inside))as ToY.
assert(Ph:Yn h h0)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgGc h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YfYT x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(YfYU(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first Ycs[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yn in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep c l Hit).
Qed.
End Qccy.
Module Qccz.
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
Import Qb3 QT Qag Qja Qsd QcJr Qfb Qd5 QaF Qao QbI Qah Qa8 QyX QyM Qkt Qtp QdI QQ QbO Qac Qai Qdh Qaq QJ Qaj QeG Ql6 QccT Qccy QcL3 QSI QTt QY QN SiteTracker QG Qay Qbx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykj s bs pl rows n bo arr tx log builder msg fence first ->forall sel,Yf2 sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(Yi2Y input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads s lower bs tx msg fence first ev rec sel).
{ refine(dispatch_history_reads input ctxt s0 k lower s ev rec sel bs pl rows n bo arr tx log builder msg fence first a b D Site U P _(proj1 X)Fr L Owner Clear Sizes).
rewrite Run;exact Time. }
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yhyg input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yhyf input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u R.
destruct(YkZ input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
intros owns R ptr len addr Own Pick Above Cell.
destruct(Sizes ptr len Pick)as(_&Bound).
pose proof Cell as(_&End);change(w2n Yy)with scratchStart in Lim.
assert(Below:w2n addr+8<=scratchStart)by lia.
destruct(YWl s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YXh Yz s s t ev rec 84 addr ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YnF s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YhE s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
assert(Post:qbb g ev rec y/\history_load_words g y bs tx msg fence first sel).
{ refine(history_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yaa _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Enter)Run Body)). }
apply(YY5 y ev rec addr _ Below(proj1(proj1(proj1 Post)))).
rewrite(proj2 Post owns(Ya3 s g _ _ _ _ _ E owns R)ptr len addr Own Pick Above Cell).
exact(f_equal(fun x=>memory x addr)E).
Qed.
Theorem history_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykj s bs pl rows n bo arr tx log builder msg fence first ->forall sel,Yf2 sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n tx) ->history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&_&_&Thp&Fm&Size&_).
intros base len Pick;specialize(Sizes base len Pick);lia.
Qed.
End Qccz.
Module Qcd0.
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
Import Qhr QFe QLn Qfk Qyx QbhK QdU Qb3 QbVI QFt QbFO Qr2 Qih Qat QZ QT Qja QCD Qfb Qd5 Qan QaF Qao QaG QbI Qah QyX QyM QaE QfJ Qtp QdI QQ QbO Qac Qji Qai Qaq QJ Qeq Qab Qaj QcKm QeG QcUs QTX QcKi QcKj QcKX Qgz QfL QcUm Qud QcV6 QcRx QcUp QcV8 QcL0 QY QaL QaQ QN SiteTracker QG Qay Qbx QoW QaT Qcu.
Import QcTR QcV9 QccS QccQ Qcc3 QccU QccV QccW Ql6 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem history_store_dispatch_region input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaw s ->YcD bs tx msg fence first s ev ->lower<=clock t ->YxL lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames ->YZ s bs tx msg fence first sel ->Yf2 sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n YG<=w2n bs ->Yam t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->w2n log+YP<=w2n base ->YA base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends Sponge Regions base len watch Own High CellW.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhze input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yiio s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
assert(Below:w2n watch+8<=scratchStart)by(pose proof(Ends base len Own);unfold YA in CellW;lia).
assert(Above:w2n log<=w2n watch)by(unfold YA in CellW;lia).
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
refine(Yiiq s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel watch Below Fetch Ms Fr Gap(YcS s ev rec St)Before After Name _ Run).
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Start:store_scratch s ev rec l z).
{ refine(YiLS s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YhE s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
assert(Writers:forall site args x body ls rt v y,lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->Yam y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiTX h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiTY y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ Regions).
- unfold YE;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcS s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\memory z watch=memory h watch).
{ split;[exact(proj1 Post)|exact(eq_trans(proj2 Post)(f_equal(fun x=>memory x watch)E))]. }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws sel lower r watch Below Above Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yaa _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Prior)En RunY EndY.
set(BundleY:=Yjh y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
assert(Still:BundleY/\ (forall origin,Yqr origin x ->Yqr origin y) ->memory y watch=memory x watch ->BundleY/\memory y watch=memory h watch).
{ intros(R&_)Eq;exact(conj R(eq_trans Eq Prior)). }
assert(ReadStep:BundleY/\Yqr x y/\ (forall ptr width a,sel ptr width ->w2n(YD bs)+64<=w2n ptr ->YA ptr width a ->memory y a=memory x a) ->BundleY/\memory y watch=memory h watch).
{ intros(R&_&Keep);exact(conj R(eq_trans(Keep base len watch Own ltac:(lia)CellW)Prior)). }
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcT s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still(YiTC h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY)_).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY base len watch Own High CellW).
- pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi1m h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yii s h bs addr E Read)Ch(YoJ s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YAh x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2P s bs pl rows n bo arr tx log builder msg fence first Gd/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:Ygg h tx).
{ apply(proj2(YgP s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6p h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcW s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YC7 s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YAj h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdY s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya3 h h bs tx msg fence first eq_refl)|].
destruct(YfD bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YmJ bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcS s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yme s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2R input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YAj x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi1v h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
refine(Still(YiTc input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre)_).
exact(history_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own High CellW). }
destruct(YiTF input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yaa _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yii s h bs addr E Read)Ch(YoJ s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read YfU input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yaa _ _ _ _ Lex))))))RunY Cut _).
exact(YAh x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|reflexivity].
refine(YAh s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem history_store_dispatch input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yaw s ->YcD bs tx msg fence first s ev ->lower<=clock t ->YxL lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames ->YZ s bs tx msg fence first sel ->Yf2 sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n YG<=w2n bs ->Yam t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->w2n log+YP<=w2n base ->YA base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcd0.
Module Qcd1.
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
Import QgB QdQ QU Qdw Quv Qge FrameIterationWork QQ QJ Qfo QcX9 Qk9 Qgz Qn6 QN Qar Qau Qae Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:mapped a ->Yaw a ->YbV bs tx log bo arr floor ->YfX bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) -> (forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq a Yf8 ep ->evaluate(Yf8,ep)=(None,b) ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YA base len p ->memory b p=memory ep p) -> (forall base len,sel base len ->24<=len) ->Yfv dir(w2n arr+128) (w2n tx)sel a ->exists hp parts records zones index,Yn a hp/\w2n hp<=w2n Yy/\ Yrw a dir(w2n tx)parts records zones index/\ (forall base len,(sel base len/\w2n arr+128<=w2n base/\w2n base+len<=w2n tx) ->forall p,YA base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(YetV a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yn in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YNJ _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YiYd a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Storage Epi base len ltac:(lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End Qcd1.
Module Qcd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QeR Qbf QtI QbNk QbIR QbIU QbOE QbIT Qat QT QDr Qao Qhq QaE QaU QqW QQ Qa9 Qy6 QfH Qac QdH Qj6 Qcp QJ Qaj QfU QY QN Qyv SiteTracker QG QKH Qay Qbx Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcZk QcZl QcF Qcu Qdw QbS QlO Qyr Qb4d QeY QJ8 QI6 QaL Qab.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem YijB(start h t:state 64 F)ev rec kb r:let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YD bs)+64<=w2n log ->YbC h log ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Ya6 h ev rec ->G h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->G t/\Ya6 t ev rec.
Proof.
intros builder M0 Site Fr Gap Kb Low Kgap KeyGap(J&Cap)Sk Order Live Init Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Fit:w2n kb+32<=scratchStart).
{ pose proof(proj1(proj1 Init))as(hp&_&_&_&_&_&Max&Bl&Tl&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max;lia. }
assert(R:Yam h bs pl rows n bo arr tx log builder msg fence first)by(exact(Yet h bs tx msg fence first _ owns(proj1(proj1 Init)) (fun b len A=>Cover b len(or_introl A)))).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Low Kgap)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ R Apart))as Rh.
pose proof(proj1 Live)as Ev.
assert(Owned:owns packet bytes)by(exact(Cover _ _(or_intror(conj eq_refl eq_refl)))).
set(P:=fun x=>G x/\Ya6 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&Current).
split;[|exact(YiC x y ev rec E Current)].
pose proof(proj1(proj1 Rx))as(top&_&_&_&Ptr&_).
refine(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y top Mx Owned Room D B Ptr _ _ Rx);intros;injection E as Mem Gl;[now rewrite Gl|now rewrite Mem]. }
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t(conj Init Live)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At(Rx&Current)En Body Flow.
destruct(YEu _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact StackZ].
pose proof(proj1(proj1 Rx))as(top&_&_&_&Ptr&_&Lim&_).
refine(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z top(path_mapped _ _ _ _ M At)Owned Room D B Ptr(fun k I=>Keys k(List.in_or_app _ _ _(or_intror I)))_ Rx).
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb2 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&Current)En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(Gl&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
+assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
split.
*refine(Yeqm x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs) (path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp)by lia. refine(YOt x z bs tx msg fence first hp hp owns hp 0(w2n bs) (proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yn;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
+apply(Yfxb x z ev rec Fr Current);[intros k _;now rewrite Gl|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVI h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&Gl).
pose proof(Yda _ _ _ _(proj1 M)At)as C.
pose proof(Yfxb x z ev rec Fr Current(YfgD x z args b ls rt o C En Body) (YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
split;[|exact End].
refine(Yif2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start en z ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap ltac:(rewrite Gl;exact Sk)So _(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x en eq_refl Rx)Body).
unfold YbC;rewrite Gl;exact(conj J Cap).
Qed.
End Driver.
End Qcd2.
Module QrM.
Import QcbC Qjg Qeb QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe5 Qg6 Qat QaF FrameIterationWork Qa5 QaG Qnh QaR QQ QaI Qb9 QJ Qaj Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QjK QcF QN Qa3 Qcu.
Import Qrc Qd7 QcU Qgw Qpe Qh0 Qbr Qac QT QsI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YijC(start s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yidk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a -> (List.In(w2n op)YfP ->forall wide:word 64->N->Prop,(wide=owns \/YPz a(w2n op) \/List.In(w2n op)YoZ) -> (forall p len,owns p len ->wide p len) ->YYA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Lemma YFi start s lower:mapped s ->YijC start s lower ->YLg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros M Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
exact(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower(path_mapped _ _ _ _ M At)Writer(Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl)).
Qed.
End Driver.
End QrM.
Module QrN.
Import QbS QY QcbC Qjg Qeb QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qg6 Qat Qdw QaF FrameIterationWork Qa5 QaG Qnh QaR QQ QaI Qb9 QJ Qaj Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QjK QcF QN QG Qa3 Qcu.
Import Qrc Qd7 QcU Qgw Qpe Qh0 Qbr QT QsI Qcs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qja QyX QyM Qcd2 QrM QcbC QvL QG Qao Qab QcK.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YijD(start s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yidk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a -> (List.In(w2n op)YfP ->w2n op<>93 ->forall wide:word 64->N->Prop,(wide=owns \/YPz a(w2n op) \/List.In(w2n op)YoZ) -> (forall p len,owns p len ->wide p len) ->YYA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Theorem YFk input ctxt s0 k head lower stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->bytes=w2n stop-w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor -> (forall x,reached driver head Yb7 x ->YbC x log) ->YijD start head lower ->YijC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root Size Base Room Bounds Journal Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
destruct(N.eq_dec(w2n op)93)as[Byte|Ne].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Origin as(pre&Past&On&Cut&Same&Hist&_).
pose proof(Journal pre(Yck head pre Past))as Names.
assert(J:YbC a log)by(unfold YbC;rewrite(f_equal globals Same:globals a=globals pre);exact Names).
pose proof(proj1(proj1(proj1 Live)))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yim input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YwU input ctxt s0 k a bs tx log D M Site Bs Ts(proj1 J)BT)as KeyGap.
unfold YYA;rewrite Byte;cbn[Y81];cbv zeta.
intros ls rt r z Enter Call Run Flow Cost(Reg&ev&rec&Fr&Small&Gap&Stack).
assert(Name:Yoy(strlit "op_tstore")=Yh guestFn_op_tstore)by(vm_compute;reflexivity).
rewrite Name in Call,Run.
unfold L,G in*;rewrite Size in Reg|-*.
destruct(YijB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p len R=>Incl p len(Base p len R))Room Bounds start _ z ev rec kb r M(reached_trans _ _ _ _ _ _ Site Call)Fr Gap Key Lo Hi KeyGap J K0 Order Stack Reg Run Flow)as(Result&End).
exact(conj Result(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap End)))))).
Qed.
End Driver.
End QrN.
Module Qcd3.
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
Import QbOb QZ QT QU Qet Qao QbI QaU Qbm QQ QbF Qbd QJ Qab QN QG Qas QbSo Qae Qad QbSr QbZ.
Import QbSn Qcq BBCopy.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qac QcCC QJN QbW Qew Qag QfI QbDV Qey Qb9 Qfo QcXC QcSH QcF Q2D Qaz5 Qcu Qar.
Local Example log_directory_checks:forallb(entry_ok(strlit "bal_accounts")YhK)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")YhK(Yh guestFn_op_log)=true/\ forallb(entry_ok(Yaf false)YhK)(functions guestAst)=true/\ keeps_key(Yaf false)YhK(Yh guestFn_op_log)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Section Log.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Theorem YijE(start a t:state 64 F)ev rec l nt r:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)a ->Ya a(strlit "ntopics")nt ->w2n nt<=4 ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB a ev rec ->YNS(Yl a)ev rec l ->YcC a ev rec ->Yj a ev 88=panSem.Word l ->Ykp a bs tx msg fence first ev ->Yad a ev ->Y7 a ->Yem a ->YzB a dir(w2n tx) ->evaluate((Yh guestFn_op_log),a)=(r,t) ->Yah r ->G a ->G t/\Ycp t.
Proof.
intros M Site Nt Nb Fr Low Gap St Logs Full Slot Res Buf A Copy Limit Call Flow((Group&Catalog) &Links).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Group as(hp&os&fs&wm&L).
change(YHg a bs tx msg fence first hp os fs wm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&LimitHp&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
pose proof(YhfD a ev rec l bs tx msg fence first hp owns Full Slot Res Group H)as Storage.
set(Q:=fun c=>w2n c+8<=w2n tx \/YfOL a hp bs tx msg owns c)in*.
pose proof Storage as(data&count&cap&_&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c W;exact(proj1(Cells c W))).
pose proof(proj1(proj1 St))as Ev.
destruct(Yvr a ev Buf A(Copy ev Ev))as(H32&G64&Gas&AlignLen&_).
assert(Aligned:YdH a ev)by(eexists;exact(conj H32 AlignLen)).
pose proof(YgCO start a ev rec l nt _ _ hp Q H Hi Below M Site Ma Fr Gap Nt Nb Ev A(Ybs a ev 16)G64 Gas)as Body.
assert(Lf:YaZ r)by(destruct r;[exact Flow|contradiction Flow]).
assert(L0:Y5C a ev rec l a).
{ split;[exact(conj St Logs)|].
split;[exact Buf|split;[exact A|split;[intros c _;reflexivity|]]].
split;[exact(conj St Aligned)|apply N.le_refl]. }
assert(Init:log_guard a ev rec l(w2n hp)Q a).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgCE|exact Storage]. }
destruct(Body a r t(reached_root _ _)Init Call Lf)as(((Sz&_) &_&Arena&_) &Bs&Ts&Keep&High&top&Le&_&_&_&_&Pt&Lim&_).
destruct Arena as(v&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yn in Pt;rewrite Hh in Pt;injection Pt as<-.
pose proof(proj1 Sz)as Stack.
assert(Span:w2n hp<=w2n v<=w2n Yy)by exact(conj Le Lim).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Cold:forall c,YiD bs tx msg(os++fs)c ->memory t c=memory a c).
{ intros c C;apply Keep;right;exists os,fs,wm;do 4(split;[assumption|]).
destruct C as[B|[T|[Msg|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
split;[|exists ev,rec;auto].
split.
- split.
+apply(YewI a t bs tx msg fence first hp v _ Group H Hh Align Span Bs Ts Dom Byte).
intros o f w O F0 W G0 c C;apply Keep;right;exists o,f,w;auto.
+destruct Limit as(h&parts&records&zones&D&Read).
assert(h=hp)by(pose proof(proj1 D)as P;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
pose proof Catalog as(q&ps&rs&zs&old&fresh&ix&PtrQ&_&_&_&_&_&_&Name&_&_&Ready&_).
assert(q=hp)by(unfold Yn in H,PtrQ;rewrite H in PtrQ;now injection PtrQ).
subst q.
destruct log_directory_checks as(C&K&I&J).
refine(YiYi a t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp v os fs wm(w2n tx)parts records zones ix Ma Catalog L Cold Hh(proj1 Span) (Yap _ _ C((Yh guestFn_op_log),a)(proj1 Ma)K _ _ Call) (Yap _ _ I((Yh guestFn_op_log),a)(proj1 Ma)J _ _ Call)Dom Byte(ex_intro _ hp(conj D(conj Read(conj Name Ready))))_).
intros b len P c Cell;apply Keep;left.
assert(Fit:w2n b+len<=w2n tx)by(destruct P as[P|P];[exact(proj1 Read b len P)|exact(proj2 Read ix Name Ready b len P)]).
unfold YA in Cell;lia.
- exact(YiM7 a t bs tx msg fence first hp v os fs wm owns L Cold Hh(proj1 Span) (eq_trans Bs BG)(eq_trans Ts TG)Dom Byte Links).
Qed.
End Log.
End Qcd3.
Module Qcd4.
Import QY Qfb QU QT QfI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qrp QZ Qgi QaF QbR QbI QQ QbF Qac QCZ QJ Qab QcKa Q6n QlL QJx QN QG Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbOb Qrp QcM QcK QbZ Qao Qfo QuS Qcd3 QcbC.
Import lemmas.
Import asm.
Import list.
Import extra.
Lemma YijF(a:S) (op:word 8)ls rt:mapped a ->160<=w2n op<=164 ->let s:=YaY a(w2w op)in QJ.entry_call s(strlit "op_log") [panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]] (Yh guestFn_op_log)ls rt ->exists nt,Ya(set_locals ls(dec_clock s))(strlit "ntopics")nt/\w2n nt<=4.
Proof.
intros M Range s(vs&Args&Code&_).
assert(Op:Ya s(strlit "op")(n2w(w2n op)))by reflexivity.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w(w2n op)-n2w 160:word 64)%w).
assert(Tval:w2n topics=(w2n op)-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w(w2n op):word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(bound:=(FEMPTY|+ (strlit "ntopics",ValWord topics)) :fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some((Yh guestFn_op_log),(bound,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],((Yh guestFn_op_log),One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs:mlstring*shape=>eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(extra.OPT_MMAP(eval s)args=Some vs)in Args;rewrite A in Args;injection Args as<-.
assert(Cs:code s=Yi)by exact(proj1 M). rewrite Cs,Look in Code;injection Code as<- <-.
exists topics;split;[reflexivity|rewrite Tval;lia].
Qed.
Theorem YijG(start pre a:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(op:word 8)lower:mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)YnS ->Yl a=Yl pre ->YbX start pre ->Yvh start pre ->Ys2 pre msg ->YsS pre bs tx msg fence first ->Y7 pre ->Yem a ->YzB pre dir(w2n tx) ->YYA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower.
Proof.
intros M Site In Same(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_)Full Floor Own Arena Copy Limit.
assert(Chain:YaI pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Low.
pose proof(proj2(Yho start pre bs tx msg fence first Full Floor Own)ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Name:Y81(w2n op)=(strlit "op_log", [panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])).
{ destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
unfold YYA;rewrite Name;cbv zeta.
intros ls rt r z Entry Call Run Flow Cost(Reg&_).
assert(Body:Yoy(strlit "op_log")=Yh guestFn_op_log)by(vm_compute;reflexivity).
rewrite Body in Entry,Call,Run.
destruct(YijF a op ls rt(path_mapped _ _ _ _ M Site)Range Entry)as(nt&Nt&Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Eq:Yl en=Yl pre)by exact Same.
refine(YijE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start en z ev rec l nt r M(reached_trans _ _ _ _ _ _ Site Call)Nt Small Fr Low Gap _ _ _ _(Ys3 pre en bs tx msg fence first ev Eq Res)_ _ Copy(YwI pre en dir _ Eq Limit)Run Flow Reg).
- change(YaB(Yl en)ev rec);now rewrite Eq.
- rewrite Eq;exact(Yfz2 pre ev rec tail l Fr Inv).
- change(QfI.YcC(Yl en)ev rec);rewrite Eq;exact(proj1(proj1(proj2 Inv))).
- change(Yj(Yl en)ev 88=panSem.Word l);rewrite Eq;exact(proj2(proj2(proj2 Inv))).
- change(Yad(Yl en)ev);now rewrite Eq.
- change(Y7(Yl en));now rewrite Eq.
Qed.
End Qcd4.
Module QrO.
Import Qk9 QrN Qcd4 Qcj Qaw Qai QY QcbC Qjg Qeb QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe5 Qg6 Qat QaF FrameIterationWork Qa5 QaG Qnh QaR QQ QaI Qai Qb9 QJ Qaj Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QjK QcF QN QG Qa3 Qcu.
Import Qrc Qd7 QcU Qgw Qpe Qh0 Qbr QT QsI Qcs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcd2 QrM QcbC QG Qao Qab QcK.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YijH(start s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yidk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a -> (List.In(w2n op)YfP ->w2n op<>93 ->~List.In(w2n op)YnS ->forall wide:word 64->N->Prop,(wide=owns \/YPz a(w2n op) \/List.In(w2n op)YoZ) -> (forall p len,owns p len ->wide p len) ->YYA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Theorem YFj input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YijH start head lower ->YijD bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root U P Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl.
destruct(classic(List.In(w2n op)YnS))as[InLog|Outside].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl). }
destruct Origin as(pre&Past&On&Cut&Same&Hist& ((Bank&_) & (Full&Floors&Owner&_) &_) &_&Copy&Limit&_).
pose proof(Yma start pre Yb7 lower M(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Past))ltac:(lia))as Arena.
exact(YijG start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide op lower M(reached_trans _ _ _ _ _ _ Root At)InLog Same Bank Full Floors Owner Arena(Copy(or_intror InLog)) (Y7e _ _ _ _ _ Limit)).
Qed.
End Driver.
End QrO.
Module Qcd5.
Import Qccn QWe Qdw Qa9 Qay Qx1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QU Qan Qao QaU QbO QbF Qai Qcp QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu.
Import QaC QbS Qd2 QjA Qan QT Qcco Qccj QbT0.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Theorem YijI input ctxt s0 k lower h root stack tail l aa ak fb z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YgM start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z) ->Yah r ->lower<=clock z ->Ready h ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early(out&Init&In)Room Sub Kind Bh Run Good Time Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,reached fb h(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->Ready en ->Ready t).
{ intros en t v a b Site.
refine(Yij8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)_ Room Sub).
exists out;exact(conj Init(QY.reached_trans _ _ _ _ _ _ In Site)). }
destruct Kind as[->|[->| ->]].
- exact(Yij2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room input ctxt s0 k _ YCb Ykl false h z r lower root stack tail l _ aa ak D op_balance_shape(proj1 account_tails_checked)Yzw Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(Yij2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room input ctxt s0 k _ Qjr.hash_tail Ykl false h z r lower root stack tail l _ aa ak D op_extcodehash_shape(proj2 account_tails_checked)Yzw Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(Yij2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room input ctxt s0 k _ size_tail YBa true h z r lower root stack tail l _ aa ak D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site.
refine(Yij7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early _ Room Sub).
exists out;exact(conj Init(QY.reached_trans _ _ _ _ _ _ In Site)).
Qed.
End Account.
End Qcd5.
Module Qcd6.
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
Import Qlt Qat Qab Qgz.
Open Scope N_scope.
Import QcTR Qqi QxR Qmq Qb3 Qau Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma ordinary_cache_motion(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet frames:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start s bs arr tx msg fence first packet ->Yfk s t bs tx msg fence first ->Yqr s t ->YfX bs pl rows n bo arr tx log buf msg fence first t frames ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws(world&item&owns&bytes&Fence&_&Owned&Size&Work&_&Live&Gap&Old&Group)Pass Motion((w&next&Loc&Place&New&NewGroup) &Journal&_).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof New as(_&_&_&_&_&Name' &_).
rewrite Ws,Name in Name';injection Name' as<-.
split.
{ exists world,next;exact(conj Loc(conj Place(conj New(conj(Journal _ _ New)NewGroup)))). }
pose proof Group as(hp&_&_&_&H&_&_&_&TF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more&T&Incl).
pose proof(YiM t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/Ynh world next bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k),bytes.
refine(conj(or_introl(Incl _ _ Fence)) (conj _(conj(or_introl(Incl _ _ Owned)) (conj Size(conj Work(conj Place(conj New(conj _(conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- intros b len Seg.
assert(C:forall c k,YV item c k ->YU bs(w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold YU;lia. }
pose proof(Motion bs(w2n arr+128-w2n bs)Low ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo&_&Phi).
assert(C:forall c k,YV item c k ->YU packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold YU in*;lia. }
pose proof(Motion packet 96 Plo ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in*;lia.
Qed.
End Qcd6.
Module Qcd7.
Import QcbD QcVW Qhy QcVU Qov QlX QccX QccY QccZ QfE Qcca Q6n Qh3 Qrp Qccb Qgz Qcce Ql6 Qccf Qk0 QdU Qccp QbI Qgf Qa9.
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
Import Qe5 Qat Qdw QbZ Qd5 QaF FrameIterationWork Qa5 QbR QaG QaR QaI QbF Qji Qb9 QpS QJ Qab Qaj Qccx QlO QiH QhE QlL QcF QN Qau QG Qa3 Qcu.
Import Qay.
Import BBCopy QbI.
Import Qccz Ql6 Qgz QoW QdU Qk0 Qjp Qj1 QaC QaQ Qac QQ Qao QrO Qcd5 Qx1 Qd2 Qan Qk9 QrN Qcd4 Qai QbS QcbC Qjg Qeb QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qat Qdw Qan QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai Qb9 QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QcF QaQ QN QG Qa3 Qay Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcd2 QrM QcbC QG Qao Qay Qab QcK.
Import SourceSemantics.
Import Qcd6 Qhr Qfb Qb3 QbR QbZ Qwg QcbB QcUj QcUe QcS0 QcUY QcVC QcVB QoW QhU Qag QlL QcTR Qpg Qlt QqM Qd5 QbF Ql6 QcPc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition ordinary_storage_entry(start head pre:S)bs pl rows n bo arr tx log buf dir msg fence first(owns:word 64->N->Prop) (Live:S->Prop):=YhO start head bs pl rows n bo arr tx log buf msg fence first Live pre/\ Yip bs pl rows n bo arr tx log buf msg fence first pre/\ Yjv head msg owns/\ exists sel,Yfv dir(w2n arr+128) (w2n tx)sel pre/\ Yf2 sel pre/\forall p len,sel p len ->owns p len.
Theorem ordinary_storage_dispatch input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->lower+1<=clock pre ->Yl a=Yl pre ->Ycp a -> ((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)YoZ) -> (List.In(w2n op)YoZ ->YZ b bs tx msg fence first owns ->Yaw b ->YiUL a b bs pl rows n bo arr tx log buf msg fence first) -> (w2n op=85 ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YxL lower a ev rec) -> (w2n op=255 ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yva a ev rec) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G(Heads&Storage&Query&sel&ReadSel&Clear&Pick)Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Live)as Pre.
pose proof Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&Order0) & (Targets&_) &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables&Sponge&Bl&End&Warm&Core&Caller&Jname&Jcap).
pose proof Warm as(e&r&aa&ak&_&_&_&Links).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygw pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yho start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yi3 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Fresh].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query Rt(YuU head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(YcS pre ev rec X)as Small.
pose proof(proj2(Yho start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaI a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhJ pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:Yal bs tx).
{ pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&_).
split;[apply YlJ|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->YYA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold YoZ in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(Yiir(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(YfD bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold YYA.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y81];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_create")=Yh(Yax 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_create2")=Yh(Yax 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yiis(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(YfD bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold YYA.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y81];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_call")=Yh(Yax 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_callcode")=Yh(Yax 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yiit(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA Quiet Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold YYA.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Y81];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_delegatecall")=Yh(Yax 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_staticcall")=Yh(Yax 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a Yar=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold YYA;rewrite IsSload;cbn[Y81];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yiiy input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old Caller(YfD bs tx msg fence first pre a ev Eq Target)Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) (YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)call z res At eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a Yar=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold YYA;rewrite IsStore;cbn[Y81];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yiiv input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak((ev,rec)::tail)ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space(proj2 Links)U P Caller(YfD bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a Yar=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold YYA;rewrite IsDestruct;cbn[Y81];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yiiu input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch255 E Xa Fr Space(proj2 Links)U P Caller(YfD bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)YfP).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->YZ a bs tx msg fence first wide ->YbB b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer(Handler wide Incl))as Leaf.
exact(proj1(YiFy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower Fetch Ma(Incl _ _(Base _ _(or_intror(conj eq_refl eq_refl))))Room Leaf E Time(conj(conj(conj T0(proj2(proj1 Live)))Caller)Stack))). }
assert(Move:Yfk a b bs tx msg fence first).
{ intros Q T0;pose proof(YiM a bs tx msg fence first owns Q(proj1(proj1 Live))T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _(fun _ _ H=>or_introl H)Both)))|intros;now right]. }
destruct(Transfer owns(fun _ _ H=>H)(proj1(proj1 Live)))as(Reg&Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet(Launch Start(proj1 Reg)Linked)Move(proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:YfX bs pl rows n bo arr tx log buf msg fence first b((ev,rec)::tail) /\Yqr a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->YiT3 start head bs pl rows n bo arr tx log buf msg fence first G x ->forall z,Yl z=Yl x ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z).
{ intros x Past _ _((Lx& (_&_&_&J) &_) &_)z F.
destruct(J Past Lx z F)as(_&_&_&_&Act&_);exact Act. }
pose proof(YiLV input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YiT3 start head bs pl rows n bo arr tx log buf msg fence first G)D U P ActiveAt(YiT4 start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets))a b op Eq Site Fetch E Time Move ltac:(rewrite IsRead;cbn;intuition discriminate)root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_&Obs&Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(YiSk input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old(YiSu a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(YiTj input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_&Obs&Keep).
exact(YiTi input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old(YiSu a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof T as(hp&_&_&_&Ptr&_).
destruct(YiUJ input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch E Time Layout(proj2(proj2(proj2 Links))) (YfD bs tx msg fence first pre a ev Eq Target)Jname(Fields Destruct ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Ys3 pre a bs tx msg fence first ev Eq Log) (YEW pre a Eq Order0)(Yzm pre a msg Eq Pack) (YBY pre a bs tx msg fence first Eq Owned)Move Old)as(_&Post&Motion).
exact(conj Post Motion). }
pose proof Bounds as(_&LB&BA&AT&_).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet((ev,rec)::tail)ltac:(lia)ltac:(lia)AT Room(Yap _ _(proj1 ws_pointer_after_init)(Yz,a)(proj1 Ma)eq_refl _ _ E) (proj2(proj2 Live))Move(proj2 Post)(proj1 Post)).
Qed.
End Qcd7.
Module Qcd8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qab QN Qar Qau.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC.
Import Qoh Qa2 ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qao Qa2 ProtectedGlobal QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QxR Qat QT Qdw QUM Qy9 QQ QJ QcWe QcSa Qb9A QcF QN Qar Qcu.
Open Scope N_scope.
Import alignment.
Import Qb99 Qb4h Qt4 QWu.
Local Example restore_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
  Definition cache_journal_clear(s:S) (bs arr tx log:word 64) :=forall world item,Yaz s world item ->Ych s world bs ->forall b len,YV item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->YGt s tx log b len.
Theorem restore_process_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yaw s ->YbV bs tx log bo arr floor ->Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YS2(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&Cache&Gap&Apart&Tables).
pose proof(YbP(strlit "ws")_(YbL(strlit "ws")9)_ restore_ws s t _(proj1 M)Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Y4j s t _ Run)as(last&W&_& ->).
destruct(YME s last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YVQ s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_& (_&_&_&Grow) &Reserve&Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top&_&_&_&Ht&At&Ct&_).
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(YmC s h hp H Ptr)as Eq;subst h.
destruct(Grow(w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1&P1&Le&_).
pose proof(YmC last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YA b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len(fun _=>False)L Size _(QcSa.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(YmC s ht hp Ph Ptr);lia. }
pose proof Ready as(_& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last(empty_locals last)bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(YrD s last world bs lo hi(Yq item)Forest Eq Room).
intros a L U;apply(Below world(w2n bs-w2n world));unfold YA;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(YiR s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(YlB s hp world item Low Ready b len Reg)as(L&Size&Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+exact(Below b len a L Size Early Cell).
+destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(Yf1f s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)Live Tables O(Clear world item Cache Place b len Seg Up Late)ltac:(intros;contradiction)ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len(fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(YmC s ht hp Ph Ptr);lia.
Qed.
End Qcd8.
Module Qcd9.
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
Import Qat Qy9 Qa5 Qbr QaR Qab Qpg Qau QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
Import Qgz Qcd8 QIg.
  Lemma YijJ(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames:YfX bs pl rows n bo arr tx log buf msg fence first s frames ->cache_journal_clear s bs arr tx log/\ exists address,Yj7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros(_&_&_&address&lo&prior&Le&Live&Floor&Gap).
split.
- intros world item Cache Place b len Seg Up Late cnt i hp r E Lt T H Ready No c k Part.
destruct Live as(count&inner&Name&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&_).
rewrite Name in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
+exfalso;apply No;exists 32;split;[cbn;auto|congruence].
+destruct(N.le_gt_cases(w2n b+len)lo)as[Low|High].
*left;pose proof(Floor _ Reg);pose proof(YnM s hp r c k Ready Part);lia.
*apply(Gap hp r H Ready Reg b len c k);[|exact Part].
right;split;[lia|exists world,item;auto].
- exists address,prior;split;[exact Live|].
intros p R;exact(N.le_trans _ _ _ Le(Floor p R)).
Qed.
End Qcd9.
Module QcdA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN Qaz Qak QcE Qfx.
Open Scope N_scope.
Import Parameters.
Import QG QBb.
Import lemmas.
Local Opaque evaluate Yi.
Import QdQ Qdk Qaq QcK.
Lemma YijK {F}(s t:state 64 F)(P:state 64 F->Prop)lower:code s=Yi -> (forall x y,Yl y=Yl x ->P x ->P y) -> (forall q args x body ls rt v z,reached QdQ.epilogue_call s q x ->YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yl call=Yl s ->P call ->P z) ->evaluate(QdQ.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Hit:reached QdQ.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(Ykw _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdE _ _ _ _ _(fun x y v H=>YiI p eq_refl x y _ H)Body)as(mid&Choose&End);pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yl(set_locals(locals s)z)=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbM _ _ _ _ _ Choose Logic.I)as(vs2&p&locals2&shape2&value&out&Args2&Lookup&E&_& ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _ eq_refl(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+exists vs2;exact(conj Args2(conj Lookup(Ykw _ _ _ _ Choose))).
+pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as<-;exact Pen.
Qed.
Import Qgz Qcd9 QuS Qfo Qcd8 Qy9 Qcu QfR Qat.
Import HostMemory.
Lemma YijL(s x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames dir:Yl x=Yl s ->Yaw s ->YzB s dir(w2n tx) ->YfX bs pl rows n bo arr tx log buf msg fence first s frames ->Yaw x/\YzB x dir(w2n tx) /\cache_journal_clear x bs arr tx log/\ exists address,Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros Same Links Limit Head.
split;[exact(Ycb s x Same Links)|].
split;[exact(YwI s x dir(w2n tx)Same Limit)|].
apply(YijJ x bs pl rows n bo arr tx log buf msg fence first frames).
exact(YgL bs pl rows n bo arr tx log buf msg fence first s x frames Same Head).
Qed.
End QcdA.
Module QcdB.
Import Qhj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6N Ql3 QbL QaG QQ QaI QaA Qab QlO QrL Qb6J QcF Qn6 QN Qap Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 Qab Qao Qap QaA QhE.
Import HostMemory.
Import QcbB QxR Qwg QhU QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma cache_root_finish(s t:S):mapped s ->evaluate(YoN,s)=(None,t) ->G s ->G t.
Proof.
intros M Run(Reg&Cold&Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoN=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(YoN,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNJ _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap(Keys(strlit "ws")eq_refl)Cold Cache).
Qed.
Theorem ordinary_cache_active(s t:S)rv:mapped s ->G s ->(~YAT s ->~YBy s ->Done t) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(YaD YF driver s)as(k&Work).
destruct(classic(YAT s))as[Stopped|More].
{ destruct(proj2(Yev3 s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root(Same s ep E Initial))))). }
destruct(classic(YBy s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(YevH s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body(Re&Cold&Cache).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YE en ev)by(change(YE(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yup en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(Yhp en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame(Yap _ _(proj1 ws_pointer_after_init) (Ynl,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
End Driver.
End QcdB.
Module QKg.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QG.
Open Scope N_scope.
  Lemma YijM {F} p(s:state 64 F)q(u:state 64 F)t:child_run p s q u ->evaluate(q,u) = (Some panSem.TimeOut,t) ->fst(evaluate(p,s)) =Some panSem.TimeOut.
Proof.
intros Edge;destruct Edge;intro Timeout.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H,H0.
change(evaluate(p,set_locals(locals s|+ (x,val))s) = (Some panSem.TimeOut,t))in Timeout.
rewrite(proj2(bool_decide_spec _)eq_refl). rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
assert(Fix:fix_clock s(None,u) = (None,u))by(rewrite<- H;apply fix_clock_evaluate).
rewrite Fix,Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord]in*.
change(evaluate(if negb(bool_decide(w=n2w 0))then p else q,s) = (Some panSem.TimeOut,t))in Timeout.
destruct(negb(bool_decide(w=n2w 0)));rewrite Timeout;reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord].
destruct(negb(bool_decide(w=n2w 0)))eqn:Nonzero; [|apply negb_false_iff in Nonzero;apply bool_decide_spec in Nonzero;contradiction].
rewrite(proj2(N.eqb_neq _ _)H1),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord].
destruct(negb(bool_decide(w=n2w 0)))eqn:Nonzero; [|apply negb_false_iff in Nonzero;apply bool_decide_spec in Nonzero;contradiction].
rewrite(proj2(N.eqb_neq _ _)H1),H2.
assert(Fix:fix_clock(dec_clock s) (r,u) = (r,u))by(rewrite<- H2;apply fix_clock_evaluate).
rewrite Fix. destruct H3 as[E|E];rewrite E;rewrite Timeout;reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite H0. rewrite H1,H2.
destruct(is_valid_value s Local key exn)eqn:Valid; [|discriminate].
rewrite(proj2(bool_decide_spec _)eq_refl), (proj2(bool_decide_spec _)eq_refl),Timeout. reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite H0. rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
rewrite Timeout. reflexivity.
Qed.
Theorem YijN {F} root(start:state 64 F)p(s:state 64 F) :reached root start p s ->forall t,evaluate(p,s) = (Some panSem.TimeOut,t) ->fst(evaluate(root,start)) =Some panSem.TimeOut.
Proof.
intros Path;induction Path;intros t Timeout; [exact(f_equal fst Timeout)|].
pose proof(@YijM F p s q u t H Timeout)as ParentTimeout.
destruct(evaluate(p,s))as[r z]eqn:Parent;cbn in ParentTimeout.
subst r. eapply IHPath. reflexivity.
Qed.
Lemma YijO r out:YV1 r out ->r<>Some panSem.TimeOut.
Proof.
unfold YV1. destruct r as[[| | | |value|tag value|event] |];simpl;intros Outcome Timeout;try contradiction;discriminate Timeout.
Qed.
End QKg.
Module QcdC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWV QT Qcn FrameIterationWork Qa5 QbU Qcs Qbr QaR QaI Qb8 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qj5 QhE.
Import QjJ QKg.
Import Qbpw Q6a QjO QaF QbU Qam Qcn QuY Qbr.
Lemma YijP {F}(head x b last:state 64 F)pc rv lower(Live:state 64 F->Prop):let a:=Ybg(YaX(dec_clock x))pc in let z:=Ykr(dec_clock x)b pc in evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->Qbr.driver_prefix head x ->live_history Live head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,z) ->evaluate(Yz,a)=(None,b) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc -> (forall j,~YbE(dec_clock x)z j) ->YxG Live head a b lower.
Proof.
intros a z Driver Limit Past History On Step Call Pc NC.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,Ykr.
do 3(rewrite Yh2L by discriminate).
rewrite(YfPg(strlit "go")Yz eq_refl _ _ _ Call Logic.I).
unfold a;cbn[Ybg YaX set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yaq=eval x Yaq)by(unfold Yaq;cbn[eval];now rewrite G).
destruct(Ye8 _ On)as(w&Test&NZ&Cl).
assert(Path:reached driver head Yb7 z).
{ eapply reached_child;[exact(Yck head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Yb7,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Yb7;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(YijN _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YCk _ _ _ _ Next)as Bound.
destruct(evaluate(YR,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
assert(Again:Yan Yaq z=true).
{ unfold Yan;rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(proj2(N.eqb_neq _ _)Pos);reflexivity. }
assert(High:lower<clock z)by lia.
exists x,pc;exact(conj Past(conj History(conj On(conj Step(conj Again(conj High(conj eq_refl(conj Pc NC)))))))).
Qed.
Lemma YijQ {F}(Live:state 64 F->Prop)head a b lower:YxG Live head a b lower ->lower+1<=clock b.
Proof.
intros(x&pc&_&_&_&_&_&High&_);change(lower<clock b)in High;lia.
Qed.
End QcdC.
