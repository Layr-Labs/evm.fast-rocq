From Candidate Require Import ProofBatch0077 ProofBatch0054 ProofBatch0046 ProofBatch0059 ProofBatch0020 ProofBatch0000 ProofBatch0036 ProofBatch0118 ProofBatch0023 ProofBatch0034 ProofBatch0007 ProofBatch0035 ProofBatch0001 ProofBatch0047 ProofBatch0078 ProofBatch0029 ProofBatch0068 ProofBatch0024 ProofBatch0039 ProofBatch0040 ProofBatch0081 ProofBatch0057 ProofBatch0012 ProofBatch0066 ProofBatch0076 ProofBatch0013 ProofBatch0088 ProofBatch0075 ProofBatch0003 ProofBatch0127 ProofBatch0100 ProofBatch0085 ProofBatch0070 ProofBatch0021 ProofBatch0129 ProofBatch0090 ProofBatch0058 ProofBatch0014 ProofBatch0002 ProofBatch0025 ProofBatch0045 ProofBatch0074 ProofBatch0083 ProofBatch0091 ProofBatch0082 ProofBatch0092 ProofBatch0073 ProofBatch0080 ProofBatch0097 ProofBatch0006 ProofBatch0026 ProofBatch0010 ProofBatch0120 ProofBatch0124 ProofBatch0126 ProofBatch0125 ProofBatch0121 ProofBatch0055 ProofBatch0084 ProofBatch0063 ProofBatch0011 ProofBatch0043 ProofBatch0062 ProofBatch0108 ProofBatch0123 ProofBatch0069 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0028 ProofBatch0072 ProofBatch0104 ProofBatch0071 ProofBatch0019 ProofBatch0114 ProofBatch0095 ProofBatch0004 ProofBatch0056 ProofBatch0065 ProofBatch0106 ProofBatch0101 ProofBatch0022 ProofBatch0098 ProofBatch0110 ProofBatch0032 ProofBatch0105 ProofBatch0087 ProofBatch0109 ProofBatch0086 ProofBatch0102 ProofBatch0103 ProofBatch0018 ProofBatch0093 ProofBatch0115 ProofBatch0079 ProofBatch0112 ProofBatch0089 ProofBatch0038 ProofBatch0041 ProofBatch0113 ProofBatch0122 ProofBatch0128 ProofBatch0094 ProofBatch0096 ProofBatch0060 ProofBatch0107 ProofBatch0099 ProofBatch0008 ProofBatch0009 ProofBatch0111 ProofBatch0052 ProofBatch0037 ProofBatch0061 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.

Module QcZR.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3N QaA Qcw Qgx QbV Qar QT Qda QU QcGM QcG9 Qb3j QcGO Qax QbG Qan Qap QcGN QaT QaF Qaj Qbk QQ QcB Qk1 Qbv QTt Quw Qab Qai QdA QN6 Qcg Qaf QJ QZA Q1e QcJ Qh4 Qaa QN QG QbK4 Qd0 Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Parameters.
Import Qwy QbfY QSs.
Theorem YidR input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygm start getter en ->reached QG.entry_call start getter en ->
(exists fp sp,FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YgkR en mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root(fp&sp&Fp&Sp&Le)Run Time Room Sub Addr Operand Init top Top.
rewrite Top in Sp;injection Sp as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Ce.
assert(M:mapped en)by exact(path_mapped _ _ _ _(conj C(YR guestAst _ s0 D))Root).
split.
- intros a High Above.
assert(Order:Yd7(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
exact(YiUy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhqA en x _ Ce Order At)High Run Time Room Sub Addr Operand Init).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite Top;exact(YKC en mid top val M Top Run).
*apply(YsV en mid _ Ce Run);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(Yfa2 en mid low val Ce A Run).
Qed.
End QcZR.

Module QcZS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QnS QT Qa3 QU QdC QbG Qan Qaj QQ Qab Qai QdA QJ QcZP QcZQ QcZR QWr QXh Qwy QcJ Qaa QN QG Qaz Qd0 Qct.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Definition YidS {F}(x y:state 64 F):=
forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Definition Y04 {F}(x:state 64 F)(watch:word 64):=
exists fp sp,FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp/\w2n sp<=w2n watch.

Lemma YidT {F} b(x y:state 64 F)v:
b=Yh guestFn_modify_state_commit \/b=Yh guestFn_jset ->
code x=Yi ->evaluate(b,x)=(Some(panSem.Return v),y) ->YidS x y.
Proof.
intros Kind C Run k I.
refine(YbG k _(Ybx k 14)b _ x y _ C Run).
destruct Kind as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).

Definition YidU:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->
reached root entry body x ->Ya x(strlit "addr")key ->Yb5 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
Y04 x watch ->Good wide out/\YidS x out/\memory out watch=memory x watch.

End Updates.

Theorem YidV input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->Ygm start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall watch,scratchStart<=w2n watch ->
YidU root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room watch High.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time(fp&sp&Fp&Sp&Le&Top).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
pose proof(YidT _ x out v(or_introl eq_refl) (proj1(path_mapped _ _ _ _ M To))Run)as Keys.
refine((fun H:(_/\memory out watch=memory x watch)=>conj(proj1 H)(conj Keys(proj2 H)))_).
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_intror High)_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo0 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymb root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_intror High)Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygm start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiV3 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y98 _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(YidR input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v key
D U P Nib Sponge Bl Arr Floor O To(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Le))))Run Time Room Sub Name Query R sp Sp)
as(Keep&Keys&_).
exact(conj Keys(Keep watch High Top)).
Qed.
End QcZS.

Module QuN.
Import Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


 
Definition YidW f:=
bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Lemma YidX f:finish_allow f=true ->YzN f=finish_other ->
f<>strlit "state_restore" ->f<>strlit "create_finish" ->YidW f=true.
Proof.
assert(Test:List.forallb(fun g=>match YzN g with
|finish_other=>bool_decide(g=strlit "state_restore") ||bool_decide(g=strlit "create_finish") ||YidW g
|_=>true end)finish_names=true)by(vm_compute;reflexivity).
unfold finish_allow;rewrite List.existsb_exists;rewrite List.forallb_forall in Test.
intros(g&In&E)Class A B;apply bool_decide_spec in E;subst g.
specialize(Test f In);rewrite Class in Test.
apply orb_true_iff in Test as[T|T];[|exact T].
apply orb_true_iff in T as[T|T];apply bool_decide_spec in T;contradiction.
Qed.

Definition YidY(en:state 64 HostMemory.HostMemory)lower:=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->G call ->
match YzN f with
|finish_other=>YidW f=true ->forall ev,YF x ev ->
if bool_decide(f=strlit "set_retdata")then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yg86 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev
else if bool_decide(f=strlit "rollback_child_access")then
(~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->
YiVR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~Yeva call ev ->YiVS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call
|finish_stack=>forall ev,YF x ev ->YdAH x ev
|finish_copy=>YevH x args
|_=>True end.

Lemma YidZ start pre a ep en lower:
mapped a ->Yl pre=Yl a ->YbR start pre ->
Yj4 a ep ->eval ep YkW=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
mapped en ->YidY en lower ->
YiVV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Ma Same Bank Protected Kind Entry M Sites.
pose proof(Yoy pre a en(Ymx pre a(eq_sym Same))
(Yoy a ep en Protected(Ymx ep en Entry)))as Through.
destruct(YYj start pre ep en Bank Kind Entry Through)
as(child&rec&parent&prev&kind&pm&rest&Chain&Link&_&Fc&_&_&_&Fp&_&Act&Cur&Par&_).
intros site f args x body ls rt r z Pick Lex Here Enter call Eval End Time.
destruct(YfSD en x site child rec parent(proj1 M)Act Cur Par Fc Fp Lex)as(ev&Ev&Fr).
pose proof(Sites site f args x body ls rt r z Pick Lex Here Enter Eval End Time)as Site.
unfold YOk;destruct(YzN f)eqn:Class;try exact Logic.I.
- intro R;exists ev;exact(conj Ev(conj Fr(Site R ev Ev))).
- exact Site.
- intros Diff No;pose proof(YidX f Pick Class Diff No)as Allowed.
unfold YiVT.
pose proof(fun R=>Site R Allowed ev Ev)as S.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+intros R;exists ev;exact(conj Ev(conj Fr(S R))).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Undo.
*intros Snap R;exact(S R Snap).
*unfold YidW in Allowed;rewrite Ret,Undo in Allowed;cbn in Allowed;rewrite Allowed.
intros R;exists ev;exact(conj Ev(conj Fr(S R))).
Qed.

Definition Yida(start s ep:state 64 HostMemory.HostMemory)lower:=
forall pre,live_history L s pre ->Yao Yar pre=true ->lower+1<=clock pre ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->Yl en=Yl ep ->
Yj4 pre en ->mapped en ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
YidY en lower/\Ycj z.

Lemma Yidb start s a ep lower:
mapped s ->reached driver s Ybv a ->
YbM bs tx log bo arr floor ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,YdD L s u lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first u frames) ->
YdD L s a lower ->L a ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->Yida start s ep lower ->
YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M At Geo Heads Stored Origin Live Epi Kind Inputs en r z Here Edge Entry Run End Time Ge.
destruct(Stored a Origin)as(frames&Head).
destruct Origin as(pre&Past&On&Cut&Same&Hist).
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Heads pre Hist On Cut)as Ready.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor
Ma Geo(proj2(proj1 Live))Head Epi)as(_&Protected&_).
pose proof(Yoy pre a en(Ymx pre a Same)
(Yoy a ep en Protected(Ymx ep en Entry)))as Through.
pose proof(path_mapped _ _ _ _(YQ _ _ _ _ Epi Ma)Here)as Men.
destruct(Inputs pre Hist On Cut Ready en r z Here Edge Entry Through Men Run End Time Ge)as(Writers&Stack).
exact(conj(YidZ start pre a ep en lower Ma(eq_sym Same) (proj1(proj1 Ready))Protected Kind Entry Men Writers)Stack).
Qed.
End Driver.
End QuN.

Module QcZT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOe QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 QSR Qa0 QwB Qk8 Qac.

Import QQ5 Q29 QyU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbQG QbQa Q87.
Import mlstring.
Import ListNotations.

Lemma Yidc {F}(ds a b c:state 64 F)parent ev:
mapped ds ->YF ds parent ->YH parent ->Yj ds parent 216=panSem.Word(n2w 0) ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent ->
evaluate(YUj,a)=(None,b) ->evaluate(Ypu,b)=(None,c) ->
YF c ev ->Yj c ev 216=panSem.Word(n2w 0).
Proof.
intros M A Fr Zero Roll Keep Merge Refund Ev.
assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YQ _ _ _ _ Roll M)as Ma.
pose proof(pre_keys YhR _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys YnE _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YfTa a c parent None(proj1 Ma)(YHP _ _ _ Ka A)Fr Acc)as Pc.
pose proof(YHP _ _ _(YfTn _ _ _ Ka Kc)A)as E.
unfold YF in E,Ev;rewrite E in Ev;injection Ev as<-.
rewrite(Pc 216 ltac:(cbn;tauto)),(Keep 216 ltac:(cbn;tauto));exact Zero.
Qed.

 
Lemma Yidd {F}(fin x:state 64 F)site args rec parent ev:
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
Yj fin rec 0=panSem.Word parent ->YH parent ->
Yj fin parent 216=panSem.Word(n2w 0) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->memory ds=memory fin ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->memory ds=memory fin ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)fin site x ->YN site(strlit "set_retdata")args ->
YF x ev ->args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yj x ev 216=panSem.Word(n2w 0).
Proof.
intros M Cur Word Fr Zero Roll Merge Creation CRoll At Here Ev Nonliteral.
destruct(Yg81 fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys&Pre)].
- destruct(Yg83 fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Pre).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea& -> &Hq)].
+pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
refine(Yidc(set_var(strlit "empty")v ds)a b c parent ev
(conj(proj1 Ms)(proj2 Ms)) (F7 rec parent Cur Word)Fr _ Ea(CRoll ds v a F5 Ea)Eb Ec Ev).
change(Yj ds parent 216=panSem.Word(n2w 0));unfold Yj;rewrite F6;exact(Creation sn mid F1 F2 F3 F4).
+rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_& <-);contradiction.
- pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Md.
assert(Z:Yj ds parent 216=panSem.Word(n2w 0))by(unfold Yj;rewrite Mem;exact Zero).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea&Pa& -> &Hq)].
+exact(Yidc ds a b c parent ev Md(EvF rec parent Cur Word)Fr Z Ea(Roll ds a Pds Mem Ea)Eb Ec Ev).
+pose proof(pre_keys Ydd _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YHP ds a parent Ka(EvF rec parent Cur Word))as E.
unfold YF in E,Ev;rewrite E in Ev;injection Ev as<-.
rewrite(Merge ds a Pds Mem Ea 216 ltac:(cbn;tauto));exact Z.
Qed.
End QcZT.

Module QcZU.
Import Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.

Import extra.
Import Qk8 QbQc QFZ Qrj Qbh QJa QbJ QhE.
Local Opaque guestAst.
Lemma Yide(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args:
YEK fin child rec parent prev ->
lreach Qcx.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] /\YpF x child/\
YF x parent/\(memory x=memory fin \/exists sn mid,
lreach Qcx.finish_body fin Ycr sn/\Yl sn=Yl fin/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(Ycr,sn)=(None,mid) /\memory x=memory mid).
Proof.
intros Facts At Here.
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
rename H1 into M,H2 into Ev,H36 into ReadyFin,H37 into ReadyC.
destruct(Yg96 fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg97 fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
rewrite Hq in Here;unfold YhR,Y4i in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YSX fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Rx:YpF(set_var(strlit "empty")v ds)child).
{ apply(Y8a mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yl sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YQ _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yac _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(Yl sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
refine(conj Args(conj Rx(conj(F7 rec parent H3 H5)(or_intror _))));exists sn,mid;auto.
- rewrite Hq in Here;unfold YhR,Y4i in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YSX fin ds Pds),Ev;reflexivity).
assert(Rd:YpF ds child)by(apply(Y8a fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Pds))|exact ReadyFin]).
exact(conj Args(conj Rd(conj(EvF rec parent H3 H5)(or_introl Mem)))).

Qed.

Lemma Yidf(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt:
YEK fin child rec parent prev ->
lreach Qcx.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->
Ya call(strlit "child")child/\YF x parent/\
exists hp ac sk,YeT call hp child ac sk/\w2n hp<=w2n child.
Proof.
intros Facts At Here Enter call Diff.
destruct(Yide fin x child rec parent prev site args Facts At Here)as(Args&Ready&Active&_).
destruct Facts as(_&_&_&_&_&_&_&_&_&M&_).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct Enter as(vs&A0&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
assert(Ch:Ya call(strlit "child")child)by exact Lm.
refine(conj Ch(conj Active _)).
destruct(Y8a x call child eq_refl eq_refl eq_refl Ready)as[Snap|Rows];[|exact Rows].
exfalso;apply Diff;exists child;exact(conj Ch Snap).
Qed.
End QcZU.

Module QcZV.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF QaW Qa5 QaR Qn6 QkI Qj5 QiC QayZ Qd5 QRc Qaxj Qje QdV Qdc Qd7.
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
Import Qdf QaA Qfn QVS QbR Qar Qje Qhv QT Qa3 QU QdV QAZ Qxs QiC QtN QkU QQ QwK QbKF Qac QcYp Qb8X Qb8Y QOK QcJ Qkk Qoh Qjh QaR QN Qaq Qas Qad Qa5 Qem QmQ QIP QbA Qd7 QcJg QmF QaI QkX QdC Qaz Qae QkP QaC Qb9 Qcj Qkp QYs.

Import QfT QlD Qj5.
Open Scope N_scope.
 
Theorem Yidg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix:
mapped s ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YF8 s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->

Yqw s dir ceiling more others zs ix ->
(forall b len,Yeo s hp dir more others zs b len \/YZ ix b len ->
forall a,YB b len a ->memory t a=memory s a) ->
Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway)
(Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow Accounts Key Dom Byte(m&Alt&AltLimit&Id&Live)Keep.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybe s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }

pose proof(proj1 Alt)as A;unfold Yo in A;rewrite Ptr in A;injection A as<-.
assert(ix=index).
{ refine(Ya7 s hp hp ix index(YaQ _ _ _ Live)
(YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YhbI parts records others zones)as Shrink.
set(common:=fun v=>records v/\others v).
pose proof(YhbH s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,Yeo s hp dir parts common zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(Ywn s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
pose proof(Ypj s t hp top dir parts parts common zones Both M Dom Byte Stop Grow(or_introl eq_refl)Accounts Pieces)as Dt.
exists top,parts,common,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact(YkD s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeOA s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Cold;right;left.
unfold YB;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.

*split;[intros r I b len P;exact(Shrink b len(Sep r I b len P))|].
split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(YeOA s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split;[exact Apart|split;[exact Scratch|split]].
++intros b len P;exact(Shrink b len(Safe b len P)).
++split.
**destruct Floor as(L&R&Z);split;[exact L|split].
--- intros ad[AA _];exact(R ad AA).
--- intros ad k b len[AA _];exact(Z ad k b len AA).
**split;[exact(N.le_trans _ _ _ Bound Grow)|split].
--- destruct Regions as(C&D&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
--- exact(conj(Shrink _ _ Registered)IndexAway).
Qed.
End QcZV.

Module QcZW.
Import QU Qap QhE Qb8 Qae QlD QcZV QaC.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QT Qa3 QZ Qd5 QQ QbDE QaE Qb9 Q7T QcJ QayZ QN Qaq Qas Qat QaQ Qad Qee Qbt QaW QeP Qcp Qct.
Open Scope N_scope.

Import QcTh.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem Yidh z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Ya call(strlit "child")ch ->YH ch ->
YeT call h ch ac sk ->Ybg call ch msg ->
Ye3 dir lo ceiling owns call ->
evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call/\Yaw call ->reg z/\Yaw z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p&parts&records&zones&ix&Ptr&Frozen&Span)Run((Tables&Catalog) &Prev).
destruct(YaN YI(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfSY call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_&Post&Keep&_&hp&old&fresh&Layout&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[split;[exact Post|]|exact(YiPh call z bs tx msg fence first hp old fresh[ac;sk]owns Layout Cold Keys Dom Byte Prev)].
pose proof(proj1 Layout)as HP;unfold Yo in Ptr,HP;rewrite HP in Ptr;injection Ptr as<-.
refine(Yidg call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yo;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End QcZW.

Module QcZX.
Import QcR Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.

Import extra.
Import Qk8 QbQc QFZ Qrj Qbh QJa QbJ QhE.
Local Opaque guestAst.

Import QcZU QcZW Qb8 QhE.
Section Rollback.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Theorem Yidi(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r z:
YEK fin child rec parent prev ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Ybg fin child msg ->
lreach Qcx.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->G call ->
(~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->
(forall sn mid,lreach Qcx.finish_body fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
memory x=memory mid ->Ybg mid child msg) ->
Ye3 dir(w2n arr+128) (w2n tx)owns call ->
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\
YeT call h kid ac sk/\Ybg call kid msg/\G z.
Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Creation Reads.
destruct(Yidf fin x child rec parent prev site args body ls rt Facts At Here Enter Diff)as(Ch&_&h&ac&sk&Rows&_).
destruct(Yide fin x child rec parent prev site args Facts At Here)as(_&_&_&Source).
destruct Facts as(_&_&_&_&_&_&_&_&_&M&_&_&_&_&Fr&_).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(L:Ybg call child msg).
{ destruct Source as[Same|(sn&mid&Path&Eq&Local&Run&Same)].
- exact(Ynu fin call child msg Same Links).
- exact(Ynu mid call child msg Same(Creation sn mid Path Eq Local Run Same)). }
split;[exact Bs|split;[exact Tx|split;[exact Msg|]]].
exists child,h,ac,sk;split;[exact Ch|split;[exact Fr|split;[exact Rows|split;[exact L|]]]].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(YcF x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yidh call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch Fr Rows L Reads Body R).
Qed.
End Rollback.
End QcZX.

Module QcZY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOe QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qxx Qm0 QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 QSR Qa0 QwB Qk8 Qac.


Import QbQG QQ5 Q29 QyU Qrj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yidj {F}(e u:state 64 F)q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "rollback_child_access")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
Yj u child 160<>panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0&w0z&D0&T0&C0).
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yftu e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YSX e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(YfB _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
lazymatch type of ATest with eval ?y _=_=>
assert(K:Ya y(strlit "child")child)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(YkV 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(YkV 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(Ymk _ _ _ _(QU.Ybd y _ _(n2w 160)K)E)as W
end.
intro Zero;unfold Yj in Zero;rewrite Zero in W;injection W as<-.
injection ATest as<-;vm_compute in Failed;discriminate.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(YfB _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QcZY.

Module QcZZ.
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
Import QbrY QbrZ Qbfr QbiB Q83 Qbi9 Qar Qb8 QFZ QY QT QyU QU2 QU QBj QZ Qap QaF QbM Qn5 Qpd QQ Qrj QaE QN Qat Qba Qgn QLD QUD QRh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Import Qcp QBM QRG QhE Qac.
Theorem Yidk {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:
YeM bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->
YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->
Yyd u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(YhR,u)=(None,z) ->source_work YI YhR u=Some k ->
Yed z parent previous bs pl rows n bo arr tx log builder msg fence first/\
Yyd z parent bs pl rows n bo arr tx log builder msg fence first/\
forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros(_& (ev&rec&a&b&Fc&_&_& (Ev&_) &_& (floor&Rows) &Links) &_)
Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:YeT u floor child a b).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeT;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(YhG s u floor a Mem Dom Byte Ra)(conj(YhG s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(Ynu s u child msg Mem Links)as Lu.
destruct(YeYt u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post&Vz).
split;[exact Post|split;[exact Vz|]].
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp&old&fresh&warm&L).
destruct(YeYs u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
M Name Fc Ru Lu L Call W)as(_&_&Keep).
pose proof(proj1 L)as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.

Theorem Yidl(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
YeM bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->
YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->Yk8 u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yjx,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:Yyd u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaN YI YhR u)as(k&W).
destruct(Yidk s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia&Va&High).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgk a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7u a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLr a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YAM parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YLr a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:Yk8 c parent previous).
{ apply(Yzf u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(Yh8P bs pl rows n bo arr tx log builder msg fence first c t YzQ parent previous r
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len&Pay).
rewrite Pay.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret&last&Body& ->);exact Name. }
assert(Keep:forall p,YH p ->spendable a p=spendable u p).
{ intros p(Lo&Hi&_);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybi,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(Yh8M a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End QcZZ.

Module QcZa.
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
Import Qar Qb8 QY QU Qm0 QZ Qap QaF Qpe QbM QaO Qn5 Qpd QRG QQ Qb9d Qxx Qrj Qb9q QaE QwB QJ Qbz Q3k QN QRa Qat Qd8 Q87 QwY QUD QbQq QRh QcZZ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem Yidm {F}(s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
YeM bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->
YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n child+280<=w2n parent ->
Yf8t u parent bs pl rows n bo arr tx log builder msg fence first ->
Ya u(strlit "out_start")(Yaa(memory s)rec 72) ->Ya u(strlit "out_size")(Yaa(memory s)rec 80) ->
(p=Yjx \/p=Yk0) ->evaluate(p,u)=(None,v) ->
w2n child+280<=w2n previous ->Yad s parent ->
YwQ v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:Yyd u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold Yj;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=YhR \/f=Ydd) ->evaluate(f,u)=(None,z) ->
Yed z parent previous bs pl rows n bo arr tx log builder msg fence first/\
Yyd z parent bs pl rows n bo arr tx log builder msg fence first/\Yf8D u z parent).
{ intros f z Case Run.
assert(Post:Yed z parent previous bs pl rows n bo arr tx log builder msg fence first/\
Yyd z parent bs pl rows n bo arr tx log builder msg fence first/\
(forall i,YmJ i ->Yj z parent i=Yj u parent i)).
{ destruct Case as[->| ->].
- destruct(YaN YI YhR u)as(k&W).
destruct(Yidk s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz&Vz&High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yj;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp&old&fresh&warm&L).
destruct(Yf8u u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
M Fr Above Name(proj1 Active)L(Sites _ _ _ _ L)Run)as(top&_&New&St&Fields&_).
pose proof(conj St(proj2 New))as Iz.
split;[exact Iz|split].
+left;rewrite Fields by(unfold Yz3;cbn;tauto);unfold Yj;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold Yz3;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(YiL u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf8G u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:Yed v parent previous bs pl rows n bo arr tx log builder msg fence first/\Yyd v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(YgAB p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ylt key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(YfU2 v parent previous(Yaa(memory s)rec 80) (Yaa(memory s)rec 72)
(YQ _ _ _ _ Arm M)Fr Ev _ _ _ _).
- unfold buffer_below_rec,Yaa;unfold Yj in Fields.
rewrite !Fields by(unfold YmJ;auto);rewrite Mem.
destruct Original as(fp&Fp&Lo&Room&End).
destruct Joint as(_& (e&rr&aa&ak&_&_&_& (Ac&_&_&Stack0) &_) &_).
unfold YF in Ac,Ch;rewrite Ch in Ac;injection Ac as<-.
destruct Stack0 as(base&sp&cap&cursor&top&_&_&_&_&_&_&_&_&Fc&_&Ct&Bound).
rewrite Fp in Fc;injection Fc as<-.
exact(conj Lo(conj Room(N.le_trans _ _(w2n previous)End ltac:(lia)))).
- unfold Ya;rewrite Words by auto;exact Hsize.
- unfold Ya;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold Yaa;unfold Yj in Fields;rewrite Fields by(unfold YmJ;auto);rewrite Mem;exact Fit.
Qed.
End QcZa.

Module QcZb.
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
Import Qbrl QbrZ Q83 Qbi9 Q99 Qar QY QyU QU QBj QvX Qm0 Qap QfN Qn5 QRG QQ Qxx Qb9q QUL QeN QN Qgn Q87 Qbro QbbN QUs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yidn(u v:state 64 HostMemory.HostMemory)child parent previous o tail
bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yk8 u parent previous ->
((tail=Yt3/\Yj u parent 216=Word(n2w 0)) \/tail=YIm) ->
Ycp u bs tx msg fence first[(parent,previous)] ->Yct u parent previous ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
Yf8t u parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Seq Ydd tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(Ypr Ydd tail _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf8u u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&New&St&Fields&_).
assert(Ic:Yed c parent previous bs pl rows n bo arr tx log builder msg fence first)
by exact(conj St(proj2 New)).
assert(Bc:Yk8 c parent previous).
{ apply(Yzf u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yz3;cbn in Hit|- *;tauto. }
pose proof(Yh8q u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> &Zero)| ->].
- assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yz3;cbn;tauto);exact Zero).
destruct(Yh8P bs pl rows n bo arr tx log builder msg fence first c v Yt3 parent previous o
(or_intror eq_refl) (YQ _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(_&Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o(YQ _ _ _ _ Succ Mu)
Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,Ybi in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End QcZb.

Module QcZc.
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
Import QN Qap Qb8 Qpd QbM Qcg.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaI Qb8R QhE QY QBM QmF Qbz Qb9 Qad QaA Qas QajE Qkz.
Lemma Yido {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YJR s bs tx msg ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya3 s child rec ->Yad s child ->Ybg s child msg ->
YeM bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
split.
{ refine(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Tables _).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
exists bs,tx;auto. }
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yj s msg 152=Word(Yx a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yj s msg 160=Word(Yx b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya7 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya7 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Yaa(memory s)msg 152=Yx a)by(change(theWord(Yj s msg 152)=Yx a);now rewrite WordA).
assert(B:Yaa(memory s)msg 160=Yx b)by(change(theWord(Yj s msg 160)=Yx b);now rewrite WordB).
assert(Apart:a<>b)by(intro Same;subst b;change(Yau a=20)in Wa;change(Yau a=52)in Wb;lia).
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB(fun E=>Apart(Ya7 s hp hp a b RA RB E)))
(conj(Y7G s hp a child RA Floor)(Y7G s hp b child RB Floor))))))).
Qed.
End QcZc.

Module QcZd.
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
Import QaA Qgd Qb8T Qqp Qar QY Qd1 QU QdC QSD Qxw Qxs Qb4D QaC Qds Qth QkU QQ Qac Qia QJO Qjh QN QaQ Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem Yidp {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->YqM w u bs tx msg.
Proof.
intros builder Mw LiveW Guard Nz B.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(YapJ w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeLZ(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
refine(YzC w fin u bs tx msg _(YyQ fin u bs tx msg FrU)).
intro R.
refine(Yf3N w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
destruct Known as[(off&I&_&Sl)|[Eq|Rg]].
+left;exists off;split;[cbn in I|-*;tauto|unfold Yj;rewrite Mem;exact Sl].
+pose proof LiveW as(_&_&_&_& (hp1&outer1&members1&_&_&Id& (_&Slot&_) &_) &_).
left;exists 32;split;[cbn;auto|unfold Yj;rewrite Mem,Eq,<-Id;exact(proj2 Slot)].
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval].
Qed.

Theorem Yidq {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
YrL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
YqM en last bs tx msg.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
enough(H:mapped last/\YqM en last bs tx msg)by exact(proj2 H).
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(YyQ en en bs tx msg eq_refl)).
- destruct IH as(Mw&Prev).
pose proof(YetO en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YQ _ _ _ _ B Mw)|].
exact(YzC en w u bs tx msg Prev
(Yidp w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Live Guard Nz B)).
Qed.

Lemma Yidr {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->YbM bs tx log bo arr floor ->Yaw x ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qd1.epilogue_call,x)=(None,ep) ->
YqM x ep bs tx msg.
Proof.
intros M Bounds Links H Run.
destruct(Y9k x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(YyQ x ep bs tx msg Eq). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
refine(YzC x e ep bs tx msg(YyQ x e bs tx msg Fe)
(YzC e last ep bs tx msg _(YyQ last ep bs tx msg Fl))).
exact(Yidq e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Fe Links)Bounds
(Y79 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W).
Qed.
End QcZd.

Module QcZe.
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
Import Qb4H Qb8f QbQp QbQ8 Qb6 QHg Qqp Q99 Qb8E Qb8 QCt Qh0 QZ Qak QbM QaO Qpd QJN QmF QUL Qcg QWI Qkm QaI Qma QwY QaA QkN Qyn QbrX Qbz9 QbzA Qdg Qar QY Qd1 QU QdC Qfb QjB Qcx QcZ Qap QfN QbY QaF QaU QQ QbP QwB QJ Qac QcZI QcZK QrS QlZ QcQY QcQl QcQX Q5n QcQC Q7h QZH Qia Qy3 QeN QaR QN Qba QuA QoN Qct Qae QYE Qd4 Qgd Qbfs Qs6 Qkz QcZc QcZd QcZ6 QUF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition Yids(s:state 64 F):Prop:=
YeM bs pl rows n bo arr tx log builder msg fence first s/\
exists child rec parent previous kind message,
Ya3 s child rec/\YiQ s rec parent previous kind message/\
w2n child+280<=w2n parent/\YTU s parent/\YH parent/\
scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\
Yad s parent/\holds(suspended_output parent rec)(memory s) /\
Ycp s bs tx msg fence first[(parent,previous)] /\Yct s parent previous/\
YjH s bs tx msg fence first parent.

End ParkedReturn.

Theorem Yidt(start x mid ep en:T)child rec parent prev rest kind message
bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->YbR start x ->
Yry x en child rec parent prev kind message rest ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first x((child,rec)::(parent,prev)::rest) ->
Yl mid=Yl x ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->
holds(suspended_output parent rec)(memory x) ->
YQN en[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first/\
Yids bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Bank(Chain&_&_&Fc&Rlo&Ord&Ahead&Fr&Room&_&_&Lk)
(Full&Floor&Own&Order) (Tables&_&_&_&Warm&Core&Links&_)Geo Storage Mid Call End Out.
set(builder:=BuilderKeyBuffer buf)in*.
assert(MidM:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
pose proof(Yidr mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
MidM Geo(Yce x mid Mid Links)
(Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Mid Storage)Call)as Rep.
pose proof(YzC x mid en bs tx msg(YyQ x mid _ _ _ Mid)
(YzC mid ep en bs tx msg Rep(YyQ ep en _ _ _ End)))as Replay.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_&_&ActiveBuf&fp&Fm&Buf).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

assert(Above:w2n child+280<=w2n parent)by lia.
assert(Low:scratchStart<=w2n prev)by lia.
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ylv _ _ _ _ _ N p r(or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Ready:YQN x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_&_&_&address&lo&prior&Low0&State&Floor0&Gap).
pose proof(proj2(proj1(Yia start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
refine(YiHR x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+refine(YfIn _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
split.
{ assert(All:YQN en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yi1h x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)]. }
destruct All as(Live&Sep);split;[exact Live|].
intros p q[Hit|[]];exact(Sep p q(or_introl Hit)). }
destruct(YiJI start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_&_&Pres&_&High&Transfer).
assert(Resources:Y5N en parent prev rest bs tx msg fence first).
{ refine(YiIF x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&MorePackets&_) &_) &_);exact MorePackets. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Ynl x en parent prev Before D0 G0 W0)as Packet.
destruct Resources as(C0&Logs).
assert(C:Ycp en bs tx msg fence first[(parent,prev)]).
{ refine(YfIn _ _ _ _ _ _ _ _ C0 _);intros p[Hit|[]];left;exact Hit. }
pose proof(YfG1 start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj1 Ex)as(Act&Cur& (ew&Empty) &Pl).
pose proof(proj1(YfU4 x x child parent prev rest Pl ltac:(lia)Bk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(Yg0x x fp child rec parent prev rest Fm Buf)as PB.
pose proof High as(Hi&Keys&_).
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fc as(_&Roof&_);lia).
assert(St:Ya3 en child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Yg9y x en child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Jx:YeM bs pl rows n bo arr tx log builder msg fence first x).
{ split;[exact(Yh7 x _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)|].
split;[exact Warm|exists child,rec;exact(conj Fc(conj Ord(conj(proj1 Ex)ActiveBuf)))]. }
destruct(Replay(YQz x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads&Cells).
assert(Active:Ybg x child msg).
{ destruct Jx as(_& (ev0&r0&a&b&_&_&_& (Ev&_) &_&_&ChildLinks) &_).
unfold YF in Ev,Act;rewrite Act in Ev;now injection Ev as<-. }
split.
- exact(Yido en child rec bs pl rows n bo arr tx log builder msg fence first
(Pres(YS bs pl rows n bo arr tx log builder fence first)Tables)Reads Fc Rlo Ord St
(Yg9z x en child rec Hi Keys4 Fc Rlo Top ActiveBuf)
(YgA2 x en child msg Fc High Cells Active)).
- exists child,rec,parent,prev,kind,message.
refine(conj St(conj Lk(conj Above(conj _(conj Fr(conj Low(conj Room(conj _(conj _(conj C(conj Packet Logs))))))))))).
+apply Ydgd;exact(Yg9y x en parent rec Hi Keys4 Fr Rlo Top PlP).
+exact(Yg9z x en parent rec Hi Keys4 Fr Rlo Top PB).
+exact(YgA0 x en parent rec Hi Fr Rlo Top Out).
Qed.

Lemma Yidu {F}(en:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent prev:
YH parent ->Yct en parent prev ->
Ycp en bs tx msg fence first[(parent,prev)] ->
YjH en bs tx msg fence first parent ->
YIA en parent bs pl rows n bo arr tx log builder msg fence first/\Yuu en parent fence.
Proof.
intros Fr Packet C Logs.
pose proof C as(owns& (hp&os&fs&ws&_&_&Limit&_&_&FM&MF&FH&_) &_).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
exact(Yg0l en bs pl rows n bo arr tx log builder msg fence first parent prev Fr Packet FM FS Logs).
Qed.
End QcZe.

Module QcZf.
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
Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR Qar QY Qcx QfN QaF QbM Qn5 QQ QJN QbQt QOb Qb9q QUL Qac QcZa QcZb Qoy QeN QN QdB Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx Qap Qpt QU Qbz QRa Qpd Qcg QaO QwY QUs QbbN Qbrp Qbrc Qfv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yidv(s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent previous:=
let builder:=BuilderKeyBuffer buf in
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ya3 s child rec/\w2n child+280<=w2n previous/\
YTU s parent/\YH parent/\
scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\
Yad s parent/\holds(suspended_output parent rec)(memory s) /\
Ycp s bs tx msg fence first[(parent,previous)] /\Yct s parent previous/\
YIA s parent bs pl rows n bo arr tx log builder msg fence first/\Yuu s parent fence.

Lemma Yidw(s u v:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent previous arm o:
Yidv s bs pl rows n bo arr tx log buf msg fence first child rec parent previous ->
((arm=Yjx \/arm=Yk0) ->
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s) ->
Yk8 s parent previous ->mapped u ->Ya u(strlit "child")child ->
Yl u=Yl(Yfj s parent previous) ->
(arm=Yjx \/arm=Yk0 \/arm=Yzi) ->
evaluate(arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable s parent+spendable s child/\
((arm=Yjx \/arm=Yk0) ->
Ya u(strlit "out_start")(Yaa(memory s)rec 72) ->
Ya u(strlit "out_size")(Yaa(memory s)rec 80) ->o=None ->
YwQ v scratchStart(w2n previous)).
Proof.
intros(Handles&Stack&Ahead&Saved&Fr&Low&Gap&Buf&SO&Chain&Pk&Logs&Floor)
Joint Bank Mu Ch Frame Cases Arm Ok.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Above:w2n child+280<=w2n parent)by lia.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yiy) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Iu:Yed u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YPw s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved Handles)). }
assert(Bu:Yad u parent).
{ apply(YiL s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous));unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycp u bs tx msg fence first[(parent,previous)]).
{ eapply YfIc;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Yct u parent previous).
{ apply(Ynl s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yuu u parent fence)by(unfold Yuu,Yj;rewrite Mem;exact Floor).
pose proof(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as Lu.
assert(Site:Qb9q.Yf8t u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm Layout.
refine(Yg0k u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Lu Fu hp old fresh warm Layout(fun _=>False)_ _ _ _ _).
- intros q Hit;left;now left.
- intros q[].
- intros l d k T U0 V0 W X q[].
- intros base len Seg q[]. }
assert(BankU:Yk8 u parent previous).
{ apply(Yzf s u parent previous);[intros;unfold Yj;now rewrite Mem|exact Bank]. }
split.
2:{ intros Which Off Size Eq;subst o;exact(Yidm s u v child parent previous rec arm bs pl rows n bo arr tx log buf msg fence first
(Joint Which) (proj1 Stack)Fr Low Gap Mu Ch Iu Bu SO View Above Site Off Size Which Arm Ahead Buf). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
replace(spendable s parent+spendable s child)with(spendable u parent+spendable u child)
by(unfold spendable,Ybi,Yj;now rewrite Mem).
destruct Cases as[->|[->| ->]].
+exact(Yidl s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
(Joint(or_introl eq_refl)) (proj1 Stack)Fr Low Gap Mu Ch Iu Bu BankU Zero View Arm Ok Above).
+exact(Yidn u v child parent previous o Yt3 bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU(or_introl(conj eq_refl Zero))Cu Pu Lu Fu Site Arm Ok).
+rewrite create_success_structure in Arm.
exact(Yidn u v child parent previous o YIm bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU(or_intror eq_refl)Cu Pu Lu Fu Site Arm Ok).
Qed.

Theorem Yidx(before s t:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent previous kind message rest result:
Yry before s child rec parent previous kind message rest ->
kind<>n2w 2 ->Yk8 s parent previous ->mapped s ->
Yids bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Ready Flow Run.
pose proof Head as(C&L&_&_&_&_&Ahead&_&_&A&R&EnLink).
set(builder:=BuilderKeyBuffer buf)in*.
destruct Ready as(Joint&e&r&p0&prev&k&m&Stack&Link&
Above&Saved&Fr&Low&Gap&Buf&SO&Chain&Pk&Reserve).
destruct(Yidu s bs pl rows n bo arr tx log builder msg fence first p0 prev Fr Pk Chain Reserve)as(Logs&Floor).
pose proof Stack as(Ev0&Cur0&_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&P16&P40).
pose proof EnLink as(L0&L8&L16&L40).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
rewrite L16 in P16;injection P16 as<-;rewrite L40 in P40;injection P40 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAE s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)
as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(Credit:=fun z:S=>spendable z parent<=spendable s parent+spendable s child).
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(Credit(Yl t));rewrite<-End;change(Credit last).
refine(Yh8U parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
- intros x y Same;unfold Credit,spendable,Ybi;rewrite !Same by(cbn;tauto);auto.
- intros p v o Which J Arm Ok.
destruct(Yidw s u v bs pl rows n bo arr tx log buf msg fence first child rec parent previous p o
(conj(proj1 Joint)(conj Stack(conj Ahead(conj Saved(conj Fr(conj Low(conj Gap(conj Buf(conj SO(conj Chain(conj Pk(conj Logs Floor))))))))))))
(fun _=>Joint)Bank Mu Ch Frame ltac:(tauto)Arm Ok)as(Pay&Range).
exact(conj Pay(Range Which Off Size)).
Qed.
End QcZf.

Module QcZg.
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
Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR Qar QY Qcx QfN QaF QbM Qn5 QQ QJN QbQt QOb Qb9q QUL Qac QcZa QcZb Qoy QeN QN QdB Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx Qap Qpt QU Qbz QRa Qpd Qcg QaO QwY QUs QbbN Qbrp Qbrc QJ QcZf Qbft QjB QcQd QbT Qab QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QZ QaA QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yidy(s mid:S)bs tx msg child:=
YqM s mid bs tx msg \/
(Yj mid child 160=panSem.Word(n2w 0) /\Yaw mid/\w2n(YE bs)+59<=w2n tx).

Definition Yidz(s:S)bs tx msg fence first child rec parent prev message cut:=
forall sn mid,reached Qcx.finish_body s Ycr sn ->
Yl sn=Yl s ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->cut<=clock mid ->
YidC s mid child rec parent prev[]bs tx msg fence first/\
Yidy s mid bs tx msg child/\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Definition Yie0(s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut:=
forall sn mid,reached Qcx.finish_body s Ycr sn ->
Yl sn=Yl s ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->cut<=clock mid ->
Yj mid rec 8=panSem.Word prev/\Yk8 mid parent prev/\
(Yj mid child 160<>panSem.Word(n2w 0) ->YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first mid) /\
Yidv mid bs pl rows n bo arr tx log buf msg fence first child rec parent prev/\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Lemma Yie1(before s:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest cut:
Yry before s child rec parent prev(n2w 2)message rest ->mapped s ->Yk8 s parent prev ->
Yids bs pl rows n bo arr tx log buf msg fence first s ->
Yidz s bs tx msg fence first child rec parent prev message cut ->
Yie0 s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut.
Proof.
intros(_&_&_&Fc&Rlo&Rhi&Ahead&_&_&A&R&EnLink)M Bank
(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Buf&SO&Chain&Full&Log)
Effect sn mid Path Eq Knd Ch Msg Body Time.
destruct(Effect sn mid Path Eq Knd Ch Msg Body Time)as((Keep&Keys&Regions&Park) &Replay&Paid).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
pose proof(Y1O s mid bs tx msg fence first Regions)as Pres.
destruct(YiIn s sn mid M Eq Body)as(D&Mono).
assert(Packets:forall p r,List.In(p,r)[(parent,prev)] ->
YH p/\w2n child+280<=w2n r/\Yct s p r).
{ intros p r[Hit|[]];injection Hit as<- <-;auto. }
destruct(YiIj s mid child parent prev[]bs tx msg fence first Packets
(YiIi s mid child rec Fc ltac:(lia)Keep Keys)D Mono Regions Park)
as((_& (_&_&K&_) &_) &_).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,List.In i[8;16;24;32;40;168;176;232] ->
memory mid(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;destruct Fc as(L&H&_).
assert(B:i<=232)by(cbn in I;lia).
apply Keep;[rewrite Yq by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in I,J;rewrite !Yq in Q by lia;lia. }
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a ltac:(lia)(YKY child a Fc(or_intror L)))).
assert(St:Ya3 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- destruct Pl as(base&sp&cap&fp&top&W);exists base,sp,cap,fp,top;unfold Yj in W|-*.
rewrite(Field 8),(Field 16),(Field 232)by(cbn;tauto).
rewrite(Keys(strlit "scratch_ptr")), (Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W. }
set(builder:=BuilderKeyBuffer buf)in*.
assert(Both:Yet mid bs pl rows n bo arr tx log builder msg fence first/\
(Yj mid child 160<>panSem.Word(n2w 0) ->YeM bs pl rows n bo arr tx log builder msg fence first mid)).
{ destruct Replay as[Replay|(Flag&Caller&Limit)].
2:{ pose proof(Pres(YS bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))as Tables.
split;[|intros NZ;exact(False_rect _(NZ Flag))].
split;[exact(YvE mid _ _ _ _ _ _ _ _ _ _ _ _ Tables Caller Limit)|split].
- exact(Yi1i mid bs pl rows n bo arr tx log builder msg fence first Tables(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yi1i mid bs pl rows n bo arr tx log builder msg fence first Tables(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
destruct(Replay(YQz s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeM bs pl rows n bo arr tx log builder msg fence first mid).
{ refine(Yido mid child rec bs pl rows n bo arr tx log builder msg fence first
(Pres(YS bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))
Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
unfold Yad,Yaa in B|-*.
rewrite(Field 24),(Field 32),(Field 40)by(cbn;tauto).
rewrite Keys by(cbn;tauto);exact B.
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
unfold Ybg,Yaa in Links|-*;unfold Yj in Cells.
rewrite(Field 168),(Field 176)by(cbn;tauto);rewrite !Cells by auto;exact Links. }
exact(conj(proj1 Jm)(fun _=>Jm)). }
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H&EndP&_);rewrite Yq by(assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YTU mid parent).
{ apply(Ydge s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
assert(Rec:forall i,i<=80 ->Yj mid rec i=Yj s rec i).
{ intros i I;unfold Yj;apply Keep.
- destruct Fc as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- apply(YKY child _ Fc);left;destruct Fc as(_&Roof&_).
assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(Out:holds(suspended_output parent rec)(memory mid)).
{ refine(holds_local _ _ _ _ SO);intros a[(i&I& ->)|(i&I& ->)].
- apply Slot;cbn in I;lia.
- apply Rec;cbn in I;lia. }
assert(Pack:Ycp mid bs tx msg fence first[(parent,prev)] /\Yct mid parent prev/\
YjH mid bs tx msg fence first parent).
{ destruct Chain as(owns&R0&Seg).
split.
- exists owns;split;[exact(Pres owns R0)|].
intros q u[Hit|[]]b len T;injection Hit as<- <-.
exact(Seg parent prev(or_introl eq_refl)b len(YfIg s mid parent prev b len Full K T)).
- split;[exact(Ynl s mid parent prev Full D Mono K)|].
intros l data cap Pub Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yj s parent 88=panSem.Word l).
{ rewrite<-Pub;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj mid l i=Yj s l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
}
destruct Pack as(Cm&Pm&Lm).
destruct(Yidu mid bs pl rows n bo arr tx log builder msg fence first parent prev Fr Pm Cm Lm)as(Own&Floor).
split;[rewrite Rec by lia;exact L8|].
split;[apply(Yzf s mid parent prev);[intros i I;apply Slot;cbn in I;lia|exact Bank]|].
split;[exact(proj2 Both)|split;[|exact Paid]].
refine(conj(proj1 Both)(conj St(conj Ahead(conj Placed(conj Fr(conj Low(conj Gap(conj _(conj Out(conj Cm(conj Pm(conj Own Floor)))))))))))).
unfold Yad,Yaa in Buf|-*;unfold Yj in Slot.
rewrite(Slot 24),(Slot 32),(Slot 40)by lia;rewrite Keys by(cbn;tauto);exact Buf.
Qed.

Theorem Yie2(before s t:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest result cut:
Yry before s child rec parent prev(n2w 2)message rest ->mapped s ->
Yie0 s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,s)=(Some result,t) ->cut<=clock t ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros(_&_&_&_&_&_&_&Fr&Gap&A&C&Link)M Deposit Flow Run Time.
destruct(creation_cut s t child rec parent prev message result(proj1 M)Flow C A Link Run)
as(sn&mid&Path&Eq&K&Ch&Msg&Body&Resume).
destruct(Deposit sn mid Path Eq K Ch Msg Body
(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Path Run Body)))
as(Slot&Bank&Joint&Ready&Paid).
destruct(Resume Slot)as(u&last&Visit&Ev&Cur&Name&Kind&_&Switch&Dispatch&End&_).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Visit).
pose proof Ready as(_& (_&_& (empty&Empty) &_) &_).
pose proof(YiJ3 mid u parent prev empty Switch Empty)as Eu.
set(Credit:=fun z:S=>spendable z parent<=spendable mid parent+spendable mid child).
assert(Frame:forall x y:S,(forall i,List.In i[32;64;192] ->Yj y parent i=Yj x parent i) ->
Credit x ->Credit y).
{ intros x y Same;unfold Credit,spendable,Ybi;rewrite !Same by(cbn;tauto);auto. }
refine(N.le_trans _ _ _ _ Paid).
change(Credit(Yl t));rewrite<-End;change(Credit last).
destruct(classic(Yj u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(Yh8u parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child _ Arm Ok.
exact(proj1(Yidw mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev Yzi o
Ready ltac:(intros[H|H];discriminate H)Bank ltac:(change(mapped(Yl x));now rewrite Same)Child(eq_trans Same Switch)
(or_intror(or_intror eq_refl))Arm Ok)).
- refine(Yh8V parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child Arm Ok.
exact(proj1(Yidw mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev Yjx o
Ready(fun _=>Joint ltac:(unfold Yj in Flag|-*;rewrite(f_equal memory Switch:memory u=memory mid)in Flag;exact Flag))Bank ltac:(change(mapped(Yl x));now rewrite Same)Child(eq_trans Same Switch)
(or_introl eq_refl)Arm Ok)).
Qed.
End QcZg.

Module QcZh.
Import Qbz QZ QcR Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.

Import extra.
Import Qk8 QbQc QFZ Qrj Qbh QJa QbJ QhE.
Local Opaque guestAst.

Import QcZU QcZW Qb8 QhE.

Import QcZX QcZY QcZg Qb8R Q3a Q7b.
Section Rollback.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Theorem Yie3(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r z:
YEK fin child rec parent prev ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Ybg fin child msg ->
lreach Qcx.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->G call ->
(~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->
w2n rec<=w2n child ->YJR fin bs tx msg ->
(forall sn mid,lreach Qcx.finish_body fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
memory x=memory mid ->Yj mid child 160<>panSem.Word(n2w 0) ->
YidC fin mid child rec parent prev[]bs tx msg fence first/\Yidy fin mid bs tx msg child) ->
Ye3 dir(w2n arr+128) (w2n tx)owns call ->
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\
YeT call h kid ac sk/\Ybg call kid msg/\G z.

Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Below Reads Effect Covered.
refine(Yidi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
fin x child rec parent prev site args body ls rt r z Facts Cover Links At Here Enter Body End R Diff _ Covered).
intros sn mid Path Same Kid Run Mem.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&Active&_&_&_&Fr&_).
destruct(Yg96 fin x site args At Here)as[Kind|(ds&_&Eq&_&_& -> &_)].
2:{ exact(Ynu fin mid child msg(eq_trans(eq_sym Mem)Eq)Links). }
pose proof(Yidj fin x site args child Active At Here Kind)as Fail.
unfold Yj in Fail;rewrite Mem in Fail.
destruct(Effect sn mid Path Same Kid Run Mem Fail)as((Keep&_) & [Replay|(Zero&_)]).
2:{ contradiction. }
destruct(Replay Reads)as(_&Cells).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,i=168 \/i=176 ->memory mid(child+n2w i)%w=memory fin(child+n2w i)%w).
{ intros i I;destruct Fr as(L&H&_).
apply Keep;[rewrite Yq by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in J;rewrite !Yq in Q by lia;lia. }
unfold Ybg,Yaa in Links|-*;unfold Yj in Cells.
rewrite(Field 168),(Field 176)by auto;rewrite !Cells by auto;exact Links.
Qed.
End Rollback.
End QcZh.

Module QcZi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnf Qak Qab Qao QN QT Qe2 QOQ Q75 QhB Qbw QdP Qbg Qag Qac QaU Qbq Qaa QG QQ QJ.
Open Scope N_scope.
Import QMu QhT QpP Qa2 Qbh Qab Qaa Qaf.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import Q9e QjB.
Definition Yie4 f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition Yie5(p:prog 64):bool:=match p with
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
YeR Yeda(YEy Yie4)h
|_=>base_leaf p end.
Example creation_checked:YeR Yie5(YEy Yie4)Ycr=true.
Proof. vm_compute;reflexivity. Qed.

Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis store:forall de dv,YedZ(panLang.Store de dv)=true ->ProofBatch0063.QhT.Ywu root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,Yie4 f=true ->YN site f args ->Yhx root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.QhT.Ywu root start P p) ->
YeR leaf(YEy Yie4)q=true ->ProofBatch0063.QhT.Ywu root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
refine(YEc q s P leaf(YEy Yie4)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(YpL _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(YpL _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(YbQ 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QhT.Ywu root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(Ydk _(YbQ 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))E).
Qed.
Theorem Yie6:ProofBatch0063.QhT.Ywu root start P Ycr.
Proof.
refine(checked_finish_phrase Yie5 _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\
tag=strlit "EvmErr" /\f=strlit "create_finish" /\YeR Yeda(YEy Yie4)h=true).
{ destruct p;try(left;exact Test).
destruct o as[[[a|] [[tag[key h]]|]]|];try(left;exact Test).
cbn[Yie5]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag&key&h&f&args& -> &Tg& -> &H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0078.Q9e.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase Yeda h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[YedZ]in S;try discriminate S;now apply store.
Qed.
End Effects.
End QcZi.

Module QcZj.
Import Qac QcZi QjB QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcR Q0K QMu Qcx QbF Qbwa QbI QaU Q9e QAA QQF QQ Qnf Qhz Qab Qao QJ QaV Qag Qmq Qp7 QcK6 QhT QcJ QN QP1 QlW Qa2 QbX Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Definition Yie7(en:state 64 F)lower(watch:word 64):=
forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->
lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
G call ->memory call watch=memory en watch ->G z/\memory z watch=memory call watch.

Theorem Yie8(en z sn mid:state 64 F)r lower watch:
mapped en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->Yi06 en bs tx msg fence first ->
Yie7 en lower watch ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
lreach Qcx.finish_body en Ycr sn ->Yl sn=Yl en ->
evaluate(Ycr,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Other Run Flow Cut Init Path Same0 Prefix.
set(Hold:=fun x:state 64 F=>G x/\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->Yev8 x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E(Rx&Same).
split;[exact(YiVP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y/\Hold y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y&My& ((Ry&W) &Same) &E&D&B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcx.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QhT.Ywu Qcx.finish_body en P Ycr).
{ refine(Yie6 Qcx.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(YfSD en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(YqJ _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[YedZ]in H;destruct(Yjn de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YVr _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydil _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YB3 _ _ _ _ _ _ _ Write).
rewrite(YdAg x de k ev dst Off Ev Dst);cbn;split;[apply(Yp5 ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
intros R;assert(Choice:YOk x f args \/step(set_locals ls(dec_clock x))y).
{ assert(Cases:YzN f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold Yie4 in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold YOk;rewrite Local;exact(YfSD en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- right;intros(Rg&Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End(Time _ _ _ _ Inside Body)Rg Same)as(Gy&W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx
(YevK x y f args body ls rt o Mx(YqJ _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal(@Yy F)Same0)|exact(f_equal(@memaddrs 64 F)Same0)|exact(f_equal(@be 64 F)Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End QcZj.

Module QcZk.
Import QcZj QcZI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qar QhB QdC QcR QbG Q0K QMu Qcx QbF QbI QaU QQ Qab Qao QJ QcZB QcZC QcZA QMf QcK5 Qp7 QcK6 QcJ Qaa QN Qaq Qa2 QG Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem Yie9 initial(ep en:state 64 F)lower base len watch:
mapped initial ->reached QG.entry_call initial YfL ep ->mapped ep ->
reached YfL ep Qcx.finish_body en ->
Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbM bs tx log bo arr floor ->
Yich ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfL ->
YEQ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL ->
Yi06 en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YB base len watch ->
Yid8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->
Yie7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)
Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+exact(Yici ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfL M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(Yicj ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfL M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y(strlit "create_finish")args).
{
destruct(Yi05 en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(YbK _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiVU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt(strlit "create_finish")args o y lower M0(Yn _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room
(YqJ _ _ _ _ _ At Empty)Enter Body End
(Yi02 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL body _ Inside All)Other R).
+exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QcZk.

Module QcZl.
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
Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem YieA {F}(a ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,YB b len p ->memory ep p=memory a p.
Proof.
intros M Links Bounds(_&_&_&addr&lo&prior&Low&State&Floor&_)Epi b len L Size End p Cell.
destruct(Y9k a ep(proj1 M)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exact(f_equal(fun x=>memory x p)Eq).
- assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Yce a e Fe Links)as Le.
pose proof(YIL a e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
destruct(YKS e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me Le Bounds(YTF e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
assert(Below:forall q,Yo e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len
Live(fun t I=>N.le_trans _ _ _ Low(Floor t I))Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QcZl.

Module QcZm.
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
Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QlD QcZl QcZ6 QaS QbR Qa3 Qqp.
Section Frame.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (Ye3 dir lo(w2n tx)owns).

Lemma YMb(s t:state 64 F):
mapped s ->covered s ->
(forall h,Yo s h ->exists top,Yo t top/\w2n h<=w2n top) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,owns b len ->lo<=w2n b ->w2n b+len<=w2n tx ->
forall a,YB b len a ->memory t a=memory s a) ->covered t.
Proof.
intros M Read Grow Dom Byte A I Keep.
pose proof Read as(h&parts&records&zones&ix&Ptr&Frozen&Span).
destruct(Grow h Ptr)as(top&End&G).
refine(covered_step dir lo(w2n tx)owns s t h top parts records zones ix Read Frozen M Ptr End G Dom Byte A I _).
intros b len P;destruct(Span b len P)as(O&L&H);exact(Keep b len O L H).
Qed.

Theorem YieB(a ep:state 64 F)bs pl rows n bo arr log buf msg fence first frames floor:
mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
(forall b len,owns b len ->88<=w2n b/\24<=len) ->
covered a ->covered ep.
Proof.
intros M Links Bounds Storage Epi Sizes Read.
destruct(evaluate_invariants _ _ _ _ Epi)as(Dom&_&Byte&_).
refine(YMb a ep M Read _ Dom Byte _ _ _).
- intros h H.
pose proof Storage as((ws&item&_&_&_&hp&_&_&_&Q&_&Max&_) &_).
unfold Yo in Q,H;rewrite H in Q;injection Q as<-.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Bounds Links Storage Epi)as(_& (_&_&_&Lift) &_).
destruct(Lift(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;auto.
- refine(YbG _ _(Ybx _ 18)_ _ a ep _(proj1 M)Epi);vm_compute;reflexivity.
- refine(YbG _ _(Ybx _ 18)_ _ a ep _(proj1 M)Epi);vm_compute;reflexivity.
- intros b len O _ Hi;destruct(Sizes b len O)as(L&Size).
exact(YieA a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi b len L Size Hi).
Qed.
End Frame.
End QcZm.

Module QcZn.
Import Qao.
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
Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QlD QcZm QbR Qab Qaa Qa2 QQF Qcx QjB QbQe QbQc Qbh QJa.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (Ye3 dir lo(w2n tx)owns).

Lemma YieC(s x:state 64 F):
mapped s ->mapped x ->be x=be s ->memory x=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) ->
covered s ->covered x.
Proof.
intros M X Byte Mem Keys C.
refine(YMb dir tx lo owns s x M C _(eq_trans(proj2 X)(eq_sym(proj2 M)))Byte _ _ _).
- intros h H;exists h;split;[unfold Yo;rewrite Keys by discriminate;exact H|lia].
- apply Keys;discriminate.
- apply Keys;discriminate.
- now rewrite Mem.
Qed.

Definition YieD(en:state 64 F):=
forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->covered mid.

Lemma YieE(en x:state 64 F)site f args:
mapped en ->covered en ->YieD en ->
f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" ->
lreach Qcx.finish_body en site x ->YN site f args ->covered x.
Proof.
intros M C Pre K At Here.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbh.reached_byte_order _ _ _ _ Path)as Byte.
assert(Step:forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->memory x=memory mid ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k) ->covered x).
{ intros sn mid Lex E Ch Run Mem Keys.
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
refine(YieC mid x(YQ _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run)).
rewrite Byte,(QJa.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
destruct K as[->| ->].
- destruct(Yg96 en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
+destruct(Yg97 en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
exact(Step sn mid Lex E Ch Run Mem Keys).
+exact(YieC en ds M X Byte Mem Keys C).
- destruct(Yg99 en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
+destruct(Yg9A en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
exact(Step sn mid Lex E Ch Run Mem Keys).
+exact(YieC en ds M X Byte Mem Keys C).
Qed.
End Switch.
End QcZn.

Module QcZo.
Import QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi.
Lemma YieF {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
YF8 s bs tx msg fence first hp old fresh warm owns ->
forall(t:state 64 F)stop,Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.




Theorem YieG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent:
mapped s ->YF8 s bs tx msg fence first hp old fresh warm owns ->
Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yaw s ->Ye3 dir(w2n arr+128) (w2n tx)owns s ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yg0h bs tx msg((old++fresh)++warm)parent fence a ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw t.
Proof.
intros M Layout(_&Cat)Links(h&parts&records&zones&ix&Ptr&Frozen&Span)End Al Grow Keys Dom Byte Keep.
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep;left;left;left.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+refine(YieF s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;apply Keep;left;left;now left.
+refine(Yidg s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;apply Keep;right;pose proof(Span b len P)as(_&_&Hi).
unfold YB in C;lia.
- exact(YiPg s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QcZo.

Module QcZp.
Import Qfv QcZH Qd5 QayZ.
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
Import QbJ QHg QbNi Q99 QT QU QOz QcR Qm0 Qap QfN QaF QbQe Qn5 QaU QRG QQ Qhz Qy0 QdW Q9K Qao QJ Qp7 QcJ QeN QN Qa2 Qb9p Q87 QLD Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcg QcQZ QcQC.
Import extra.
Import SourceSemantics.

Import QaA Qgd Qb6 Qar QbF Qd4 Qkz QRv QiD QaI Qaz QaQ.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Lemma YieH(u z:state 64 F)child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->YH parent ->w2n child+280<=w2n parent ->
Ya u(strlit "child")child ->Ya en(strlit "child")child ->
YF u parent ->Ybh u ->Yet u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yid5 bs tx msg fence first u parent ->
YF8 en bs tx msg fence first hp old fresh warm owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Ydd u(Yh guestFn_incorporate_child_on_success)en ->
evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,Yg0h bs tx msg((old++fresh)++warm)parent fence watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous&rest&Pl&Cur&Pk&C&Logs)Rows Cover Visit Run.
assert(Stack:Ya3 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:Yed u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YV5 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr&Al&Max&_).
refine(YqN en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
_ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Ygl;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yg0l u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own&Floor).
destruct(Y6D u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L)as(Log&Union).
set(R:=Yg0h bs tx msg((old++fresh)++warm)parent fence).
assert(Entry:YiX en parent R).
{ destruct Log as(l&data&count&cap&Slot&Vec&Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(Yf8O u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf8W u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YAM parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Early].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply Yp5;[exact Fr|cbn in J;intuition lia|lia]|
apply Yp5;[exact Fr|lia|lia]]. }

exact(Yf8r u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch'
Ptr Limit Band(or_introl(or_intror eq_refl))Away Entry Union Run).
Qed.

End Body.
Import Qb56 QbAU QbAV Qb47 QbAW QcJ QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa2 QU QcR QY Qap Qae QaO Qad QT.
Open Scope N_scope.
Import Qb47 Qb9g QbK Qll QaF Qm0 Qah QYq QbAa Qb9p QPV QLD QZ Qax QbAX.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf8J).
Local Example YfDk:arena_check Yf8K success=true/\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)YfDU=true.
Proof. vm_compute;split;reflexivity. Qed.


Import QcZH QcZo QlD Qaa Qae QcZI QwT Qk8 QbI Qfv QayZ QiD.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma YieI(en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:
YEK en child rec parent prev ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
lreach(Yh guestFn_finish_child)en site x ->YN site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw call ->
Ye3 dir(w2n arr+128) (w2n tx)owns call ->
forall ev,YF x ev ->
(YH ev ->Yid5 bs tx msg fence first x ev) ->
YiVS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet.
destruct Facts as(_&_&_&ew&_&_&_&_&_&M&Ev&Cur&_&Slot&_&Placed&Low&High&_&_&_&_&_&_&_&Emp&_).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
assert(Empty:Ybh x)by exact(YqJ _ _ _ _ _(Yac _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydd).
{ destruct(Yg99 en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg9A en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YSX en ds P);exact Ev.
- split;[unfold Ya;rewrite(YSX en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch&Actual& ->).
unfold YF in Actual,Active;rewrite Actual in Active;injection Active as<-.
destruct Here as(_& <-).
destruct(YcF x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yet x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya1 call x bs tx msg fence first eq_refl _
(Yd0 call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(YvE x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yce call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YF8 call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached Ydd x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Yf8L success call z hp _(proj1 YfDk)Mx H Al Lim Body Logic.I)as(top&Stop&Align&Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YieH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)L Cover Visit Body)as Keep.
split.
2:{ intros a LowA;apply Keep;right;pose proof L as(_&_&_&_&F&_);lia. }
refine(YieG call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L(proj1 R) (proj2 R)Reads Stop Align Grow _ Dom Byte Keep).
- intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YfDk)key I)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qah.Yap key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body).
Qed.
End Body.
End QcZp.

Module QcZq.
Import Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.



Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Definition YieJ(en:state 64 HostMemory.HostMemory)lower:=
forall site f args x body ls rt r z,
(f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success") ->
lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->G call ->
forall ev,YF x ev ->
if bool_decide(f=strlit "rollback_child_access")then
(~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->
YiVR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~Yeva call ev ->YiVS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.



End Driver.
End QcZq.

Module QcZr.
Import QaX QdX QdH Qid.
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
Import QaA Qgd QcM Qb4H QfJ Qb6 Qqp QbpB Qar QdC QSD Qxw Qbe Qaj QcO QaC QbB Qa4 QQ QaL Qcm Qab QJ Qac Qfy Qb8g Qiv Qie QcZ4 Qia QcZ5 Qpk QN QG Qad Qct Qd1 Qb8j.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qb8h Qb8 Qap Qjf Qmq Qs6 QaF QY QuN QcJ Qcu.

Lemma YieK {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor child:
mapped x ->YbM bs tx log bo arr floor ->Yaw x ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qd1.epilogue_call,x)=(None,ep) ->
YH child ->Ybg x child msg ->Ybg ep child msg.
Proof.
intros M Bounds Links H Run Fc Link.
destruct(Y9k x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(Ynu x ep child msg(f_equal memory Eq)Link). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Y79 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Fe Links)Bounds Live W)as(_&_&High&_&Groups).
apply(Ynu last ep child msg(f_equal memory Fl)).
exact(Yf42 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
Live High Groups Fc(Ynu x e child msg(f_equal memory Fe)Link)).
Qed.

Lemma YieL {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child
(Live:state 64 F->Prop)lower:
mapped head ->reached driver head Ybv a ->
YbM bs tx log bo arr floor ->Yaw a ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,YdD Live head u lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first u frames) ->
YdD Live head a lower ->(forall x,Yl x=Yl a ->Live x) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->Yl en=Yl ep ->
Yj4 a ep ->YF en child ->Ybg en child msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act.
destruct(Stored a Origin)as(frames&Data).
destruct Origin as(x&Past&On&Cut&Same&Hist).
destruct(Heads x Hist On Cut)as(_&_&_&J).
destruct(J Past(Prev x(eq_sym Same))a Same)as(_&_&_&_&Warm&_).
destruct Warm as(ev&rec&aa&ak&Fc&_&_& (Ev&_) &_&_&L).
unfold YF in Act,Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
exact(Ynu ep en ev msg(f_equal memory Eq)
(YieK a ep bs pl rows n bo arr tx log buf msg fence first frames floor ev(path_mapped _ _ _ _ M Site)
Geo Links Data Epi Fc L)).
Qed.
End QcZr.

Module Qr3.
Import QmT QaV Qcf Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.

Import QcZq QLZ QfA QuN Qbe QbB.
Lemma actual_child_path {F}(mid ep:state 64 F):
Ya mid(strlit "done")(n2w 1) ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv mid YfL ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybv mid YHJ mid).
{ change(reached(If YzR YHJ panLang.Skip)mid YHJ mid).
eapply reached_child;[apply reached_root|exact(branch_run YzR YHJ panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq Qd1.epilogue_call YYE)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybv mid YYE ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run YkW Ypc YfL ep(n2w 0)Kind).
Qed.
Section Driver.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.


Let L:=fun s=>G s/\Ycj s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower:=
forall pre,live_history L s pre ->Yao Yar pre=true ->lower+1<=clock pre ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->Yl en=Yl ep ->
Yj4 pre en ->mapped en ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->G en ->
forall child rec parent prev,YEK en child rec parent prev ->
Yj en parent 216=panSem.Word(n2w 0) ->
YieJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.



End Driver.
End Qr3.

Module Qvd.
Import Q6n QR1 Qqp Qbyz QcZn QcZm QcZp Qaz QcZh QcZg Qb8R Q7b QjB QiI Qcg QmT QaV Qcf Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.

Import QcZq QLZ QfA QuN Qbe QbB.

Import QcZr Qr3 QcZI Qkt Qb8 Qkz QbwG Qb8R QcZd Qb8T.
Lemma YieM {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child slot
(Live:state 64 F->Prop)lower:
mapped head ->reached driver head Ybv a ->
YbM bs tx log bo arr floor ->Yaw a ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,YdD Live head u lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first u frames) ->
YdD Live head a lower ->(forall x,Yl x=Yl a ->Live x) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->Yl en=Yl ep ->
Yj4 a ep ->YF en child ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord slot) ->
w2n slot<=w2n child/\YJR en bs tx msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act Cur.
destruct(Stored a Origin)as(frames&Data).
destruct Origin as(x&Past&On&Cut&Same&Hist).
destruct(Heads x Hist On Cut)as(_&_&_&J).
destruct(J Past(Prev x(eq_sym Same))a Same)as(Runtime&_&_&_&Warm&Core&_).
pose proof(head_reads a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(conj(Yh7 a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Core)Warm))as Read.
split.
2:{ refine(Yf3M ep en bs tx msg Eq _).
exact(proj1(Yidr a ep bs pl rows n bo arr tx log buf msg fence first frames floor
(path_mapped _ _ _ _ M Site)Geo Links Data Epi Read)). }
destruct Warm as(ev&rec&aa&ak&Fc&_&Gap& (Ev&Cont&_) &_&_&L).
unfold YF in Act,Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord slot))in Cur;rewrite Eq in Cur.
change(FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord slot))in Cur.
rewrite(proj1(proj2 High))in Cur by(cbn;tauto);rewrite Cont in Cur;injection Cur as<-;lia.
Qed.
Section Driver.


Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.


Let L:=fun s=>G s/\Ycj s.

 
Definition YieN(en:state 64 HostMemory.HostMemory) (lower:N) :=
forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->lower+1<=clock mid ->
Ye3 dir(w2n arr+128) (w2n tx)owns mid.

Definition YieO(start s ep:state 64 HostMemory.HostMemory)lower:=
forall pre,live_history L s pre ->Yao Yar pre=true ->lower+1<=clock pre ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->Yl en=Yl ep ->
Yj4 pre en ->mapped en ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->G en ->
forall child rec parent prev,YEK en child rec parent prev ->
Yj en parent 216=panSem.Word(n2w 0) ->
Ybg en child msg ->
Ye3 dir(w2n arr+128) (w2n tx)owns en ->
(exists stop,bytes=w2n stop-w2n packet/\Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower) ->
YieN en lower.


Lemma YieP start head a b ep lower stop sel:
Ye3 dir(w2n arr+128) (w2n tx)owns a ->
w2n(YE bs)+59<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
bytes=w2n stop-w2n packet ->
mapped head ->reached driver head Ybv a ->
YbM bs tx log bo arr floor ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,YdD L head u lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first u frames) ->
Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower+1<=clock b ->
YdD L head a lower ->L a ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head lower sel ->
(forall en z result child rec parent prev,
Yl en=Yl ep ->reached driver head Qcx.finish_body en ->mapped en ->Yaw en ->
evaluate(Qcx.finish_body,en)=(result,z) ->lower<=clock z ->YEK en child rec parent prev ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
evaluate(Ycr,sn)=(None,mid) ->lower<=clock mid ->
YidC en mid child rec parent prev[]bs tx msg fence first/\Yidy en mid bs tx msg child) ->
YieO start head ep lower ->
finish_rows_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros AtReads KeyGap Cover Len M At Geo Heads Stored Done E Cut Origin Live Epi Kind Arm Ge Body Event Provide
pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero.
destruct(Stored a Origin)as(frames&Data);
pose proof(path_mapped _ _ _ _ M At)as Ma;
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Geo(proj2(proj1 Live))Data Epi)as(_&Protected&_).
assert(Stable:forall x,Yl x=Yl a ->L x).
{ intros x Same;destruct Live as((R&Links) &ev&slot&Fr&Small&Gap&Stack).
split;[split;[exact(Yf9 a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Yce a x Same Links)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya3(Yl x)ev slot);rewrite Same;exact Stack.
}
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&Act&Cur&_).
pose proof(YieL start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child L lower
M At Geo(proj2(proj1 Live))Heads Stored Origin Stable Epi Entry Protected Act)as Kid.
destruct(YieM start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child rec L lower
M At Geo(proj2(proj1 Live))Heads Stored Origin Stable Epi Entry Protected Act Cur)as(Rec&Read).
assert(ReadsEn:Ye3 dir(w2n arr+128) (w2n tx)owns en).
{ apply(Ynv _ _ _ _ ep en Entry).
refine(YieB dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2(proj1 Live))Geo Data Epi _ AtReads).
destruct(proj1(proj1(proj1 Live)))as(hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low&Size&_);auto. }
assert(Packed:Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower).
{ destruct Origin as(x&Past&Enabled&Tick&Same&H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank&Keys).
pose proof(Yi08 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank
(Yi0A bs tx msg fence first x Keys)Epi Kind Entry Protected)as Frames.

unfold L,G in Live,Ge,Gn,H;rewrite Len in Live,Ge,Gn,H.
exact(proj1(Body a b At Done E ltac:(lia)
(ex_intro _ x(conj Past(conj Enabled(conj Tick(conj Same H)))))Live ep Epi Kind
(actual_child_path a ep Done Epi Kind)Arm Ge en r z Here Edge Entry Run Flow ltac:(lia)Gn Frames)).
}
enough(Prep:YieN en lower).
{ assert(Advance:forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->
Ye3 dir(w2n arr+128) (w2n tx)owns mid/\
(Yj mid child 160<>panSem.Word(n2w 0) ->
YidC en mid child rec parent prev[]bs tx msg fence first/\Yidy en mid bs tx msg child)).
{ intros sn mid Lex E0 Ch R0.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[v|]eqn:K.
- exact(YfS2 sn mid v K ltac:(congruence)R0).
- rewrite(proj1 creation_shape),evaluate_eqn in R0;cbn[evaluate_body eval]in R0;rewrite K in R0;discriminate. }
subst mid;split;[exact(Ynv _ _ _ _ en sn E0 ReadsEn)|].
intro Nonzero;split;[|left;exact(YyQ en sn bs tx msg E0)].
split;[intros a0 _ _;exact(f_equal(fun z0=>memory z0 a0)E0)|].
split;[intros key _;exact(f_equal(fun z0=>FLOOKUP(globals z0)key)E0)|].
split.
- intros O X;exists O;split;[exact(Yg7 en sn _ _ _ _ _ _ E0 X)|auto].
- intros p0 q0 _ b0 len _ addr _;exact(f_equal(fun z0=>memory z0 addr)E0). }
pose proof(YaO _ _ _ _(Yac _ _ _ _ Lex))as Tm.
rewrite Run,R0 in Tm;cbn[snd]in Tm.
split;[exact(Prep sn mid Lex E0 K Ch R0 ltac:(lia))|].
intro Nonzero.
exact(Event en z r child rec parent prev Entry(Yn _ _ _ _ _ _ At
(Yn _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here))Men(proj2 Gn)
Run ltac:(lia)Facts sn mid Lex E0 K R0 ltac:(lia)). }
assert(Switch:YieD dir tx(w2n arr+128)owns en)
by(intros sn mid Lex E0 Ch R0;exact(proj1(Advance sn mid Lex E0 Ch R0))).
intros site f args x body ls rt o last[->| ->]Lex Named Enter call Eval End Cost Reg ev Ev.
- assert(B:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite B;intro Diff.

refine(Yie3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x child rec parent prev site args body ls rt o last Facts Cover Kid Lex Named Enter Eval End Reg Diff Rec Read _ _).
+intros sn mid Path E0 Ch R0 _;exact(proj2(Advance sn mid Path E0 Ch R0)).
+exact(Ynv _ _ _ _ x call eq_refl(YieE dir tx(w2n arr+128)owns en x site _ args Men ReadsEn Switch(or_introl eq_refl)Lex Named)).
- assert(B:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
rewrite B;intro Nonempty.
pose proof(Ynv _ _ _ _ x call eq_refl(YieE dir tx(w2n arr+128)owns en x site _ args Men ReadsEn Switch(or_intror eq_refl)Lex Named))as ReadCover.
refine(YieI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x last child rec parent prev site args body ls rt o Facts Cover KeyGap Lex Named Enter Eval End Reg ReadCover ev Ev _).
intro Placed;unfold G in Reg;rewrite Len in Reg.
exact(Packed site args x body ls rt o last Lex Named Enter Eval End Cost Reg ev Ev Placed Nonempty). }
refine(Provide pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn(ex_intro _ stop(conj Len Packed))).
Qed.
End Driver.
End Qvd.

Module QcZs.
Import Qad.

Import Qiv QcZh Qkt QcZj QcZk QcZI Qvd QcZm QcQU QcZn Qjf Qqp QjB QaS QbR Qa3.
Import SourceSemantics.
Import Qa4 Qdg QbB Qbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qgd Qar QhB Qd1 QU QdC QbG Qcx Qh0 Qxs QaX QaU QQ QaL Qab Qcu QJ Qac QcZ7 QcZ6 QcZ9 QcYp QcYq QlD Qmq Qp7 Qia QdD QcJ QiI QN Qaq Qct Qra QcZA QcK6 QbI QbF Qaa QcZD QcZB QcZE QMf QcZF QOu Qb8j QG QaF QcZG Qao Qa2 Qaz QcZH QOz Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Theorem creation_covered start s lower(sel:word 64->N->Prop):
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YEQ a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
(forall base len,sel base len ->88<=w2n base/\24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbM bs tx log bo arr floor ->
(forall a,YdD L s a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x) ->
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower+1<=clock b ->YdD L s a lower ->
L a ->Ye3 dir(w2n arr+128) (w2n tx)sel a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->G ep ->
YieO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin(Ga&Sa)Read ep Epi Kind Path Arm Ge
pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet
sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames&Head).
pose proof(Y4S _ _ _ _ _ Read)as Keep.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links&Protected&Move).
assert(Frames:Yi06 en bs tx msg fence first).
{ destruct Origin as(x&Past&Enabled&Tick&Same&H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank&Keys).
exact(Yi08 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank
(Yi0A bs tx msg fence first x Keys)Epi Kind Entry Protected). }
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybh a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
assert(Cov:Ye3 dir(w2n arr+128) (w2n tx)sel en).
{ apply(Ynv _ _ _ _ ep en Entry).
exact(YieB dir tx(w2n arr+128)sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2 Ga)Bounds Head Epi Sizes Read). }
enough(C:Ye3 dir(w2n arr+128) (w2n tx)sel mid).
{ destruct C as(h0&ps&rs&zs&ix&Ptr&Fr&RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick&RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(YiIn en sn mid Men E0 R0)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_&_&Byte&_).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite E0).
refine(YMb dir tx(w2n arr+128)sel en mid Men Cov _ Dom
(eq_trans Byte(f_equal be E0))_ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp&_&_&_&Ptr&_&Max&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Stop&Gt&_).
exists top;auto.
- rewrite<-(f_equal globals E0:globals sn=globals en).
refine(YbG _ _(Ybx _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- rewrite<-(f_equal globals E0:globals sn=globals en).
refine(YbG _ _(Ybx _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YB in Cell;lia. }
refine(Yie8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p
Men(YqJ _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames _
Run Flow ltac:(lia)Gn Lex E0 R0).
assert(Restore:Yich ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfL).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yicq bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&slot&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yicr bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YQ _ _ _ _ Epi Ma)Bounds Seed0
(YfgA ep site call eq_refl(@Yid2 HostMemory.HostMemory ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi02 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfL ep Path(Publish a At Names))as All.
refine(Yie9 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YQ _ _ _ _ Epi Ma)HereEn(YqJ _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames(proj1(Sizes base len Pick))
(proj2(Sizes base len Pick))High Cell _).
exact(proj2(Body a b At Done E ltac:(lia)Origin(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow ltac:(lia)Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End QcZs.

Module QcZt.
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
Import QaA Qgd Qbfv QbWX Qbfw Qbfx Q3a Qbrf Qbrg Q5J Q7a Qb6 Qqp Qar QY QT QU QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QkU QQ Qbn QJ Qac Qag QcZg Q7b QcZL QcZd Qb8g Q5n QcQk QcQo QeN Qjh QN Qba Qgn Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YieQ(x y:T)bs pl rows n bo arr tx log buf msg fence first floor address:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl y=Yl last) ->
YqM x y bs tx msg/\Yj4 x y/\Yb6 x y bs tx msg fence first.
Proof.
intros M Links Bounds Live(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
pose proof(Yce x e Xe Links)as L.
split.
- exact(YzC x e y bs tx msg(YyQ x e bs tx msg Xe)
(YzC e last y bs tx msg
(Yidq e last bs pl rows n bo arr tx log buf address msg fence first floor Me L Bounds Le W)
(YyQ last y bs tx msg Ye))).
- destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me L Bounds Le W)as(_&_&High&Move&_).
split;[exact(Yoy x e y(Ymx x e Xe)(Yoy e last y High(Ymx last y Ye)))|].
intros O U.
exact(Ya1 last y _ _ _ _ _ Ye O(Move O(Ya1 x e _ _ _ _ _ Xe O U))).
Qed.

Lemma YieR(x y:T)child:
YH child ->Yj4 x y ->spendable y child=spendable x child.
Proof.
intros(L&Roof&_) (High&_).
change(w2n child+280<=2965299200)in Roof.
change(forall a,scratchStart<=w2n a ->memory y a=memory x a)in High.
unfold spendable,Ybi,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.

Lemma YieS(x sn y:T)child(rec parent prev:word 64)rest bs pl rows n bo arr tx log buf msg fence first floor:
YH child ->mapped x ->scratchStart<=w2n rec ->Yaw x ->
YbM bs tx log bo arr floor ->
Ycp x bs tx msg fence first((parent,prev)::rest) ->
YQN x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Ycr,sn)=(None,y) ->
YidC x y child rec parent prev rest bs tx msg fence first/\
YqM x y bs tx msg/\spendable y child<=spendable x child.
Proof.
intros Fr M Low Links Bounds Chain Park Eq K C NZ Run.
split;[exact(YidG x sn y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Low Links Bounds Chain Park Eq K C NZ Run)|].
destruct Park as((address&Live) &_).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgOe sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(YieQ x y bs pl rows n bo arr tx log buf msg fence first floor address M Links Bounds Live
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as(Replay&High&_).
split;[exact Replay|rewrite(YieR x y child Fr High);reflexivity].
Qed.

Theorem YieT(s en z h last t:T)child(rec parent prev:word 64)rest tail err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yaw s ->YbM bs tx log bo arr floor ->
scratchStart<=w2n rec ->Ycp s bs tx msg fence first((parent,prev)::rest) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl t=Yl last ->
YQN s((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
YaK s child rec tail ->Yjf child rec tail ->
YidC s t child rec parent prev rest bs tx msg fence first/\
YqM s t bs tx msg/\spendable t child<=spendable s child.
Proof.
intros M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park Chain Geo.
split;[exact(YidH s en z h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park)|].
destruct Reserve as(owns&Rt&Seg);destruct Park as((address&Live) &Sep).
destruct(Yglr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJG s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YK6 _ _ _ _ Handler)as(u&Restore&Tail).

destruct(YiJN s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fr Fee Bounds Live)as(L&MoveSep).
destruct(YieQ h u bs pl rows n bo arr tx log buf msg fence first floor address
Mh(Lh Links)Bounds L(Ygls h u Mh Restore))as(Replay&High&Move).
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylt _ YYX eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Yglq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YMH u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }

split.
{ set(builder:=BuilderKeyBuffer buf)in*.
pose proof Live as(_&_&_&_&_&_&_&Tables&_).
destruct(Yglx s h bs pl rows n bo arr tx log builder msg fence first child Fr Fee Tables)
as(Pass&_&FirstReplay).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
destruct(Yglx u t bs pl rows n bo arr tx log builder msg fence first child Fr Change
(Move O(Pass O Tables)))as(_&_&FinalReplay).
exact(YzC s h t bs tx msg FirstReplay(YzC h u t bs tx msg Replay FinalReplay)). }
pose proof(Yh8i u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
pose proof(YieR h u child Fr High)as U.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Eq:Yy en=Yy s)by(change(Yy(Yl en)=Yy(Yl s));now rewrite Pre).
pose proof(proj1(Yr7 s en child rec tail Eq Chain))as Ce.
pose proof(Yh8f en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yl t)child<=spendable(Yl s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yl h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.

Theorem YieU(s:T)bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message tail empty cut:
mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yaw s ->YbM bs tx log bo arr floor ->
scratchStart<=w2n rec ->w2n child+280<=w2n parent ->YH parent ->
Ycp s bs tx msg fence first[(parent,prev)] ->
YQN s[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first ->
YaK s child rec tail ->Yjf child rec tail ->
(forall sn mid,reached Qcx.finish_body s Ycr sn ->
Yl sn=Yl s ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit s s mid child message ->
YidC s mid child rec parent prev[]bs tx msg fence first/\
Yidy s mid bs tx msg child/\spendable mid child<=spendable s child) ->
Yidz s bs tx msg fence first child rec parent prev message cut.
Proof.
intros M Fr Act Empty Links Bounds Low Above Fp Reserve Park Chain Geo Normal sn mid Path Eq K Ch Msg Run Time.
enough(Step:YidC s mid child rec parent prev[]bs tx msg fence first/\
Yidy s mid bs tx msg child/\spendable mid child<=spendable s child).
{ destruct Step as(Frame&Replay&Pay);refine(conj Frame(conj Replay _)).
apply N.add_le_mono;[|exact Pay].
assert(Keep:forall i,i<=192 ->Yj mid parent i=Yj s parent i).
{ intros i I;apply(proj1 Frame).
all:destruct Fp as(_&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- destruct Geo as(_&Gap&_);rewrite Yq by lia;lia.
- apply(YKY child _ Fr);right;rewrite Yq by lia;lia. }
unfold spendable,Ybi;rewrite !Keep by lia;reflexivity. }
destruct(classic(Yj s child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ destruct(YieS s sn mid child rec parent prev[]bs pl rows n bo arr tx log buf msg fence first floor
Fr M Low Links Bounds Reserve Park Eq K Ch Fail Run)as(F&Re&P);exact(conj F(conj(or_introl Re)P)). }
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory s)).
destruct(Ygm0 _ _ _ _ _ _ Path(proj1 M)K Ch Msg Z Run)
as(d&done&Site&C&N&Same& [(rv&Body&End)|(err&h&last&Body&_&Err&H&Handler&End)]).
- apply(Normal sn mid Path Eq K Ch Msg Run Time);split;[exact Zero|].
exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Body End))))).
- destruct(YieT s d done h last mid child rec parent prev[]tail err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve(eq_trans Same Eq)Body H Err Handler End Park Chain Geo)as(F&Re&P);exact(conj F(conj(or_introl Re)P)).
Qed.
End QcZt.

Module QcZu.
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
Import QaA QkP Qbrr Qbfx QbrX QbiQ Qb6 Qqp Q82 QUF Qdg Qar QY QT QU QdC QjB Qcx QZ Qap QaF QQ QJ Qac Qag QcZg QcZt QcZe Q7b QMf QcK6 QCo Q5n QeN Qkm QaI QmS QN Qaq Qba Qgn QmE Qad Qbp Qct Qae Qaz QcQF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YieV(en mid:T)child(rec:word 64)message bs tx msg fence first(frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qcx.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
Yb6 en x bs tx msg fence first ->Yaw x ->YXQ bs tx msg fence first x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Yy mid=Yy y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
Yaw y/\w2n(YE bs)+59<=w2n tx/\YeP x y bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->forall b len,Yev en p b len ->
forall a,YB b len a ->memory y a=memory x a).

Lemma YieW(en mid:T)child(rec parent prev:word 64)rest message bs pl rows n bo arr tx log builder msg fence first:
w2n rec<=w2n child ->Yam en bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->mapped en ->YF en child ->YH child ->
Ycp en bs tx msg fence first((parent,prev)::rest) ->Yaw en ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target/\
w2n child+280<=w2n(message+n2w 32)%w/\YiF en bs tx msg fence first target) ->
YieV en mid child rec message bs tx msg fence first((parent,prev)::rest) ->
YidC en mid child rec parent prev rest bs tx msg fence first/\
Yidy en mid bs tx msg child/\spendable mid child<=spendable en child.
Proof.
intros Ord Tables Low M A Fr(owns&R&Seg)Links Ret(target&Read&Above0&Held)Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Yh8x en en mid child message hp Fr M A H Cap Ret)
as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

destruct(YgrI en x bs pl rows n bo arr tx log builder msg fence first _ _ Step Tables)
as(Pass&_).
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YXQ bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yhzz en bs tx msg fence first key Held)as(wide&T&Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))
(proj2 Safe(strlit "frame_mem_ptr")ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)Zero Code Len Addr Cell Msg Small Bound Pass
(Yty en x bs tx msg fence first owns _ _ R Step Links)Tgt Body MG D B)
as(Wy&Ky&Caller&Limit&Reg&Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
2:{ split.
- right;split.
+unfold Yj;rewrite Mem,Wy;[exact Zero|].
destruct Fr as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
+exact(conj(YG3 y mid MG D B Caller)Limit).
- refine(N.le_trans _ _ _ _ Debit).
assert(Keep:forall i,i<=192 ->Yj mid child i=Yj x child i).
{ intros i I;unfold Yj;rewrite Mem;apply Wy.
destruct Fr as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
unfold spendable,Ybi;rewrite !Keep by lia;reflexivity. }
split;[intros q Above Off;rewrite Mem,(Wy q Above);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(YiS y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
Qed.

Lemma YieX(start x en:T)bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message rest cut:
mapped en ->YbR start x ->Yj4 x en ->
Yry x en child rec parent prev(n2w 2)message rest ->
Yaw en ->YbM bs tx log bo arr floor ->
Yids bs pl rows n bo arr tx log buf msg fence first en ->
YQN en[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first ->
Yi06 en bs tx msg fence first ->
(forall sn mid,reached Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit en en mid child message ->
YieV en mid child rec message bs tx msg fence first[(parent,prev)]) ->
Yidz en bs tx msg fence first child rec parent prev message cut.
Proof.
intros Me Bank High(Chain&_&_&Fc&Low&Gap&Ahead&Fr&Room&A&R&Link)Links Geo
(Joint&ev&r&p&pr&k&m&Stack&Lk&Above&_&_&_&_&_&_&Reserve&_)Park Frames Create.
destruct(Yh8K start x en child rec _ Bank Chain Low High)as(Ce&Sep).
pose proof Stack as(Ev0&Cur0& (empty&Empty) &_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Lk as(P0&P8&_).
pose proof Link as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
refine(YieU en bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message
_ empty cut Me Fc(proj1 Ce)Empty Links Geo Low Above Fr Reserve Park Ce Sep _).
intros sn mid Path Eq K Ch Msg Run Time Ret.
refine(YieW en mid child rec parent prev[]message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ltac:(lia) (proj1(proj1(proj1 Joint)))Low Me(proj1 Ce)Fc Reserve Links Ret _(Create sn mid Path Eq K Ch Msg Run Time Ret)).
pose proof(proj1 Ret)as Zero.
destruct Frames as(kid&slot&par&Active&Current&_&_&_&kind&pm&Tag&Msg0&Target).
unfold YF in Active;rewrite(proj1 Ce)in Active;injection Active as<-.
rewrite(proj1(proj2 Ce))in Current;injection Current as<-.
rewrite(proj1(proj2(proj2 Link)))in Tag;injection Tag as<-.
rewrite(proj2(proj2(proj2 Link)))in Msg0;injection Msg0 as<-.
exact(Target eq_refl Zero).
Qed.
End QcZu.

Module Q6Q.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition YjI(en:state 64 HostMemory.HostMemory)lower(GoalAt:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->Prop):=
forall u v hp len rv,reached Qcx.finish_body en(Yh guestFn_set_code)u ->
YXQ bs tx msg fence first u ->
Ya u(strlit "code")hp ->Ya u(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
G u ->GoalAt u v.

Definition history_setter_heap(u v:state 64 HostMemory.HostMemory):=
Yb6 u v bs tx msg fence first/\
forall more,Y7 u bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->YB b l watch ->
memory v watch=memory u watch.

Definition Yqx(u v:state 64 HostMemory.HostMemory):=
forall w,scratchStart<=w2n w ->Y04 u w ->YidS u v/\memory v w=memory u w.

Lemma history_finish_from_creation start s lower sel:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbM bs tx log bo arr floor ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,YdD L s a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s Qcx.finish_body en ->Ybt en log ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->
YXo Qcx.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s Qcx.finish_body en ->Ybt en log ->
YjI en lower history_setter_heap) ->
(forall en,reached driver s Qcx.finish_body en ->Ybt en log ->
YjI en lower Yqx) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge
en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(YidL en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (Yn _ _ _ _ _ _ Path Here))
Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qcx.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here)))
Sponge Floor Arr _ _ _ _).
- destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size[Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:YdD L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames&Head).
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates Qcx.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p(path_mapped _ _ _ _ Ma Hit)_ Geo
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
ltac:(split;reflexivity)Room base len(Sub _ _(Incl base len Sel))Low Cell _).
+intros q size[Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+intros more Next.
exact(Words en(Yn _ _ _ _ _ _ At Hit)
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
base len p Sel Low Top Cell more(fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp&os&fs&ws0&_&_&_&_&Tx&Fence&_).
destruct Cell;lia. }
destruct Origin as(x&Pr&On&Low&Same&Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Same;exact Ma).
pose proof(Yce a x(eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:Yj4 x en).
{ destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On ltac:(lia)ev rec tail(conj A(conj C Spill)))as Head.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(proj2(proj1 Ga)) (Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(Yoy x a en(Ymx x a Same)
(Yoy a ep en Protected(Ymx ep en Entry))). }
destruct(YYj start x ep en Bank Kind Entry High)
as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage x Hist On ltac:(lia)child rec _ Chain)as Head.
refine(YidI start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry
(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Path Here))
(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(YgG en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:Ybt a log).
{ pose proof(Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
destruct(Heap en(Yn _ _ _ _ _ _ At Hit)
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells en(Yn _ _ _ _ _ _ At Hit)
(Ymb Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y04 u w).
{ intros w Bound.
destruct Bank as(ev&slot&tail&root&stack&Ex&_).
destruct(proj1 Ex)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
destruct Cursor as(sp&Ptr&Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as<-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O&R&Seg).
destruct(Seg p q I base size Rel)as(Held&Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_&_&_&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End Q6Q.

Module Qv8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcM QfY Qbld QY QaJ Qc4 QaX Qb4 Qak QcO Qab QaE Qcu QnH Qac Q0o QpL QcVE Qas Qat Qad Qan Qbe QaC QbB Qa4 QQ QaL Qcm Qai QJ QcYs QrG QcYu QcYv Qov Qiv Qie Qtx QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QtO Q6Z QuV.

 
Theorem YieY input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ykb head lower Live ->YiUT head(lower+1+1)Live ->
YiZk start head(lower+1)bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x ->Yrk start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->Y5h head(clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,QbB.driver_prefix head x ->Yao Yar x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(Yibn Live head last Past x Pr ltac:(unfold cut in*;lia)). }
refine(Yibj input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- clear Past;intros x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y(prefix_next _ _ _ Past On Run)Next Low)as Hy.
destruct(Yibb Live head x y Past On Run Next Hy)as(Lx&Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:Yl y<>Yl x).
{ intro E;revert Change;unfold Y6W,Yj.
rewrite(f_equal(@memory 64 HostMemory.HostMemory)E:memory y=memory x).
intros[N|(? &_&N)];exact(N eq_refl). }
pose proof(Ready x Past On ltac:(lia))as Hist.
destruct(Writers x y j Past On Run Next ltac:(lia)W Lx Hist Ly Old Diff)as(End&Call).
split;[intro C;exact(proj2(End C)hp ws item next Hp X Y)|].
intros pc u op a NC Pc Visit Fetch Exec Back No Rest.
assert(TimeX:lower+1<=clock x)by lia.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
assert(LocalSite:reached driver head YA a)
by exact(YlR _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
refine(proj2(Call pc u op NC Pc Visit Fetch Exec Back No LocalSite _)hp ws item next Hp X Y).
apply(Yi31 a op);[|exact No|].
+intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiUO.
*now left.
*right;now left.
*right;right;now left.
*right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(lia)Lx Hist a op eq_refl LocalSite Fetch No Mem)].
+intros Range;exact(YGa start a x(proj1 M)Visit eq_refl
(Fuel x Past On TimeX Hist a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.
End Qv8.

Module Qlq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnp QjL Qhl Qga Qn2 Qdg QY QaX Qbe QaF Qaj QcO QbB Qa4 QQ QaL Qcm Qai QaE QJ Qiv Qov QcPS QN QG Qat Q6r Qav QT Qau QcYs QaM Qcz Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YieZ {F}(start head:state 64 F)lower(Live Extra:state 64 F->Prop):=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<clock y ->live_history Live head x ->Live x ->Live y ->
YqX head(clock y) ->Extra x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
YgFw(dec_clock x)y j ->YBs y base/\YEx x y credit.

Lemma YV3 {F}(head:state 64 F)lower Live:
YqX head lower ->Ykb head lower Live.
Proof.
intros Past x Prefix On Time _ a b _ _ _ _.
destruct(Past x Prefix On ltac:(lia))as(base&n& (G&ev&rec&E&_&Al&_) &Cap).
split;[exists n;split;[exact G|unfold Yayu;lia]|].
intros child H;unfold YF in H,E;rewrite E in H;injection H as<-;exact Al.
Qed.

Theorem Yiea input ctxt s0 k head lower Live limit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YlJ(Yc4 head) ->lower<=limit ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->limit<clock x ->
live_history Live head x/\YgDA x) ->
(forall cut,lower<=cut ->Ykb head cut Live ->
forall x,live_history Live head x ->Yao Yar x=true ->cut<clock x ->YbR start x) ->
YieZ start head lower Live(YbR start) ->YqX head limit.
Proof.
intros D start M Root U P Seed Low Earlier Banks Due.
assert(Go:forall n cut,clock head<=cut+n ->limit<=cut ->meter_steps head cut).
{ induction n as[|n IH]using N.peano_ind;intros cut Bound Le.
- intros x y Past On Run Next Time.
pose proof(YaE _ _ _ _(Yck head y
(QbB.prefix_next head x y Past On Run)));lia.
- pose proof(IH(cut+1)ltac:(lia)ltac:(lia))as Older.
pose proof(YgCz head(cut+1)Seed Older)as Prev.
assert(LocalSteps:YgD1 start head cut).
{ apply(YgFz input ctxt s0 k head cut D M Root
(fun x Pr On Time=>proj2(Earlier x Pr On ltac:(lia)))).
intros x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(proj1(Earlier y(QbB.prefix_next head x y Pr On Run)Next ltac:(lia)))as H.
destruct(Yibb Live head x y Pr On Run Next H)as(A&B).
refine(Due x y Pr On Run Next ltac:(lia) (proj1(Earlier x Pr On ltac:(lia)))A B
_ Bank Arena base credit Meter Cap j Work Pending).
rewrite Eq;exact Prev.
+destruct(Older x y Pr On Run Next ltac:(lia)base credit Meter Cap)as(m& (Gas&Al) &Max).
split;[exact Al|intros e _ _ _ _;exists m;auto]. }
intros x y Pr On Run Next Time base credit Meter Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Banks(cut+1)ltac:(lia) (YV3 head _ Live Prev)x
(proj1(Earlier x Pr On ltac:(lia)))On ltac:(lia))as Bank.
pose proof(Yn _ _ _ _ _ _ Root(Yck head x Pr))as At.
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl At ltac:(lia))as Ar.
destruct(LocalSteps x y Pr On Run Next Time Bank Ar base credit Meter Cap)as(Al&Other).
destruct(YgD0 start x y credit(path_mapped _ _ _ _ M At)Ar Bank Run(proj1 Meter)Other)as(m&Gas&Max).
exists m;exact(conj(conj Gas Al)Max). }
exact(YgCz head limit Seed(Go(clock head)limit ltac:(lia) (N.le_refl _))).
Qed.
End Qlq.

Module Q8v.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qac Qkp QN Qaq Qas Qad Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qpf QOv QNV Qd7 QbA QcL.


Import QnJ QlG QmL QmQ QwD QfT.

Import QLx Qrx QnQ QEv QyQ.

Import Qoi QH7 QQ.

 
Lemma Yieb {F}(s t:state 64 F)dir bound hp top parts records zones ix:
YdQ s dir(YPm bound) ->
YcM s hp dir parts records zones ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall c l,Yeo s hp dir parts records zones c l \/YZ ix c l ->
forall a,YB c l a ->memory t a=memory s a) ->
YdQ t dir(YPm bound).
Proof.
intros(h&ps&rs&zs&Old&Read&Idx&Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Ys1 s hp dir).
pose proof(YKM _ _ _ _ _ _ Old)as Mini.
assert(Seen:Yqw s dir(w2n bound)ps req zs ix).
{ exists hp;split;[exact Mini|split;[split;[|exact Idx]|auto]].
intros c l J;exact(Read c l(YGL _ _ _ _ _ _ _ _ _ _ Old J)). }
assert(W:forall c l,Yeo s hp dir ps req zs c l ->
forall a,YB c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YGL _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YOo s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I
ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop&New& (R&Ix) &_).
exists stop,ps,req,zs;refine(conj New(conj R(conj Ix _))).
refine(Yhar s t hp dir ps req zs _ _ W).
intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.

Lemma Yiec(s:S)dir bound:
YdQ s dir(YPm bound) ->
(forall hp,Yo s hp ->w2n bound<=w2n hp) ->
Yh8 s(YcW(YPm bound)).
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists)Low hp name Ptr G.
rewrite(proj1(proj2 D))in G;injection G as<-.
specialize(Low hp Ptr).
assert(Ext:forall p k,YPm bound p k ->YcW(YPm bound)hp p k).
{ unfold YcW,YPm;intros;split;lia. }
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(Ext p k(Read p k J)).
- intros ix N R p k J;exact(Ext p k(Idx ix N R p k J)).
- intros ad J k;exact(YDM s _ _ ad _ _ Ext(Lists ad J k)).
Qed.

Lemma Yied(s:S)dir bound:
YdQ s dir(YPm bound) ->
YyI s dir(w2n bound) /\YQt s dir bound(dimword 64).
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists).
split;[exists h,ps,rs,zs;exact(conj D(conj Read Idx))|].
exists h,ps,rs,(YGu zs(fun _ _=>YPm bound)).
split;[exact(YhdC s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p&len&Bound&Lo&Hi)].
unfold YPm in Bound;left;lia.
Qed.
End Q8v.

Module QcZv.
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
Import Qir QcM Qbm6 Qbld Qah QaX Qbe QcO QbB Qa4 QQ Qab QpL QN Qaq Qas Qad QcTl QeW QfJ QcL Qb9 Qfi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qs9.
 
Theorem Yiee(head:S)lower tx packet old:
mapped head ->w2n tx<=w2n packet ->
(exists ws,YbU head tx ws old) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
exists ws item,YaC x ws item) ->
YiPm head lower packet ->
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
forall ws item,YaC x ws item ->YpA tx old item.
Proof.
intros M C(w0&First)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(YiPn head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws&item&Cache).
intros w next New.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Yck head a P))as Ma.
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YV,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y6W a b ws(Yx item)))as[Change|Same].
+destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit&Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+pose proof(YgxE a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End QcZv.

Module QcZw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QZ Qbp3 QFF Qkj QvW QxF QzO QH7 QWT QfT QiC Qb7a Qc4o Qboy QmF QAJ Qc4a Qyk QtW Qac QaR Qjz Qkp QvL Qar QaA Qaq.
Import HostMemory.
Import QbG Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yief(s t:S)dir tx:
Yl t=Yl s ->Yps s dir tx ->Yps t dir tx.
Proof.
intros E(L&h&ps&rs&zs&D&Gap).
split;[exact(YAg s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(Yt1 s t h dir ps rs zs E D)|exact Gap].
Qed.

 
Theorem Yieg(s:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)
msg fence first hp sources:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yps s dir tx ->
Y7 s bs tx msg fence first(fun b len=>owns b len \/YdB sources b len) ->
(forall p k,YdB sources p k ->w2n fence<=w2n p) ->
Yo s hp ->w2n msg+176<=w2n packet ->Ybz s msg ->
Ykq s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp-w2n fence)
(YdB sources).
Proof.
intros owns bytes Packet(Reads&h&ps&rs&zs&D&End)Tables Above Ptr Room(A&K).
pose proof Tables as(_&_&_&_&_&_&_&_&Tx&Fm&_).
pose proof(YhbJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:YQt s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold YU in*;lia. }
split.
- exact(YhVl s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp
(YhVK s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl))ltac:(lia)Ptr
(YibW s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(Yh3n s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)sources _ Above).
destruct Together as(top&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (_&Limit) &_).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End QcZw.

Module QAb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qar QbG QsF QiC Qd5 QmF QAJ Qbp4 QFF Qac QzO QcZw QaR Qas QtW QKw Qad Qc4r QIP.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Ymi(t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:=
Y7 t bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
memaddrs before=memaddrs t/\be before=be t/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).

Theorem Yieh(tailfin before b:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
Ymi tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Ygl tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yic tailfin hp0 sources(YdB sources) ->
Yo tailfin hp0 ->
(forall r,List.In r sources ->Yau r=32 ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) ->
(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yx r)) ->
96<=bytes ->w2n msg+176<=w2n packet ->
Yl8 b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yps before dir tx ->Ybz b msg ->
Yl b=Yl before ->
(forall p k,YdB sources p k ->w2n packet+96<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (YdB sources).
Proof.
intros owns bytes(Tables&Db&Bb&Keep&Keys)Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yo before hp0)by(unfold Yo in*;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/YdB sources p k).
pose proof(YhVp tailfin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(Yh43 tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.

assert(Above:forall p k,YdB sources p k ->w2n packet+96<=w2n p).
{ intros p k(r&I&W&J);pose proof(Yre tailfin hp0 r p k(proj1(Rows r I W))J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(YhVo tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:Yo b hp0).
{ change(Yo(Yl b)hp0);rewrite Frame;exact Hb. }
refine(Yieg b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources
Packet(Yief before b dir tx Frame Limits)
(YuN before b bs tx msg fence first ext Frame Eb)_ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End QAb.

Module QBE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QZ Qbp3 QFF Qac QaR Qaq Qkj QvW QtW QxF.
Open Scope N_scope.

 
Definition Yrv {F}(t before:state 64 F)tx packet:=
YkE t before tx/\
FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\
forall p len a,YU p len packet 96 ->YB p len a ->
memory before a=memory t a.

Lemma Yiei {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:
Y7 t bs tx msg fence first owns ->owns packet bytes ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs t ->be before=be t ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) ->
(forall k,List.In k Yq3 ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->
Yrv t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
split.
- exact(conj Dom(conj Byte(Yh42 t before bs tx msg fence first owns packet bytes
Tables Own Len ltac:(lia)ltac:(lia)Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap(Lo&Hi);apply Keep;intros i I E;subst a.
rewrite Yq in Lo,Hi by lia;unfold YU in Gap;lia.
Qed.

Theorem Yiej {F}(t before b:state 64 F)tx packet hp outer sources:
Yrv t before tx packet ->Yl b=Yl before ->
Yix t tx hp outer sources ->
Yic t hp sources(YdB sources) ->
Yix b tx hp outer sources/\
((forall p len,YdB sources p len ->YU p len packet 96) ->
Yic b hp sources(YdB sources)).
Proof.
intros(Snap&Ts&Keep)Frame Directory Rows.
pose proof(YLQ t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(YLQ before b tx hp outer sources AtBefore
(YDj before before b tx Frame(YTT before tx))_).
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(YSt before b hp sources _ Frame _).
refine(YgJC t before hp sources _ Rows(proj1 Snap)(proj1(proj2 Snap))_).
intros p len a J;exact(Keep p len a(Clear p len J)).
Qed.

Lemma Yiek {F}(b mid:state 64 F)tx hp outer sources(Y:word 64->N->Prop):
Yix b tx hp outer sources ->
Yic b hp sources(YdB sources) ->
YkE b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) ->
(forall p len,YdB sources p len ->Y p len) ->
Yb8(YdB sources)b mid ->
Yix mid tx hp outer sources/\Yic mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(YLQ b mid tx hp outer sources Directory Snap Ts)
(YgJD b mid hp sources _ Y Rows(proj1 Snap)(proj1(proj2 Snap))Incl Keep)).
Qed.
End QBE.

Module QcZx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QbNe Qar Qxs Qia QZH Qb4C QtN Qas.
Open Scope N_scope.

 
Theorem Yiel {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
(exists addr,YjT x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->
exists address lo prior,w2n tx<=lo/\low<=lo/\
Yrl x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\
YQP lo prior/\
YiHO x prior(YiLU bs tx msg fence first x frames lo).
Proof.
intros(_&_&_&address&old&prior&Lower&Live&Floor&Gap)
(addr&other&Second&High).
assert(addr=address).
{ pose proof Live as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Yg0V x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior other Live Second)
as(small&Meet&Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A&B);exact(N.max_lub _ _ _(Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R(proj1(proj1(Spec _)J))b len c k _ S).
destruct Ob as[A|(Above&Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End QcZx.

Module QcZy.
Import QcZx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA Ql7 QcM Qol Qb4H Qb6 Qqp Qbae Qar QY Qd1 Qah QQ Qfy QpL Qia QN Qaq Qas Qm1 Qad Qgd QdC QaQ Qxs QbpH QaC QfJ QZH Qb4C QrP Qct QtN QaI.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yiem {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->YIr x y log ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
forall low,(exists addr,YjT x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->
exists address lo,low<=lo/\

Yh4S bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first
(fun r=>forall ws item,YaC x ws item ->Yav(YZ r)item)y lo.
Proof.
intros M Links(Before&After&Bo&Arr&_)Run Pass
Store low Extra.
pose proof Store as((ws&item&Gaps&Placed&Live&Rt) &_).
destruct(Yiel x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)
as(address&lo&prior&Lower&High&Rx&Floor&Gap).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn&inner&_&_&Dir&_&Tables&_).
pose proof Tables as(h&os&fs&wm&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YgXW x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Regs Before ltac:(lia)Run Rx)as Ry.
destruct(YgXV y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L&Rows&Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_& (_&_&_&_&_& (top&old&fresh&warm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,Yo x hp ->Ybe x hp row ->
Yf1 prior(Yx row) ->forall u j,YZ row u j ->YU b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large].
- pose proof(proj1(YIt x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(YgXX x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len
Rx Rt(or_intror(or_intror Seg))Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold YU in Clear|-*;tauto.
Qed.
End QcZy.

Module QuM.
Import Qxs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA Ql7 QcM Qol Qb4H Qb6 Qqp Qbae Qar QY Qd1 Qah QQ Qfy QpL Qia QN Qaq Qas Qm1 Qad QcZy QbpH QvW QtW Qd5 QsF QmT QJ Qac Qct QdC QfJ QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YsX {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists hp0 outer sources hp old fresh warm,
Yo t hp0/\Yix t tx hp0 outer sources/\
Yic t hp0 sources(YdB sources) /\
(forall w q,YaC before w q ->Yav(YdB sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
forall row,List.In row sources ->Yau row=32 ->
low<=w2n(Yx row) /\
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.

Definition Yien {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
forall low,(exists addr,YjT x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->
YsX low t before bs pl rows n bo arr tx log buf msg fence first.

Lemma Yieo {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
Yien x t t bs pl rows n bo arr tx log buf msg fence first ->
(forall w q,YaC before w q ->YaC t w q) ->
Yien x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h&outer&src&hp&o&f&a&Ptr&Dir&Ready&Clear&Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj(fun w q Q=>Clear w q(Back w q Q))Other)))).
Qed.

 
Theorem Yiep {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,ep) ->YIr x ep log ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Ypc,ep)=(None,fin) ->Yl t=Yl fin ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
YaC x ws item ->YaC t ws item ->
Yien x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(Yiem x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)
as(address&lo&Low&Live).
pose(Good:=fun r=>forall w q,YaC x w q ->Yav(YZ r)q).
destruct(Yh4U bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t lo
(or_intror(ex_intro _ ep(ex_intro _ fin(conj(YQ _ _ _ _ Epi M)(conj Live(conj Root End)))))))
as(s&Safe&Mem&Dom&Byte&Heap).
destruct(Yh4T bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t s lo Safe Mem Dom Byte Ts)
as(hp0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peers&Floor&Pair&Layout&Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,Yo s p ->Yo t p)by(unfold Yo;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k(r&I&W&S)B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P&Al&Lim&_&_&_&_&_&Bs0&Ts0&_).
refine(YqN s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout
(H _ P)Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
+now rewrite Bs,Bs0.
+now rewrite Ts,Ts0.
+intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High&Clear&_);split;[lia|exact Clear].
Qed.
End QuM.

Module QcZz.
Import QlG Q8v QzO QH7 Qq8.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcM Qbld Ql3 Qax QaX Qbe Qcs QbN QcG QcO QbB Qa4 QaL Qft QfO Qao QJ QcTl QpL QaS Qfc Qaa QN Qab QeG Qah QbR Qcm QfT Qiv QdV Qad Qaq QQ Qac Qae QrG Qaf Qkp QmQ Qas QnJ QcYw QYs Qia Qbae Qb4H Qqp Qd1 Qar QmT Qpk QFF QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q84.

 
End QcZz.

Module Qca0.
Import QlG Q8v Qee QcZl Qpk Q5S Qdr QcY3 Qxs QzO QH7 QuM Qq8.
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
Import QaA Qgd QcM Qb4H QfJ Qb6 Qqp QbpB Qar QdC QSD Qxw Qbe Qaj QcO QaC QbB Qa4 QQ QaL Qcm Qab QJ Qac Qfy Qb8g Qiv Qie QcZ4 Qia QcZ5 Qpk QN QG Qad Qct Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yieq {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->YbM bs tx log bo arr floor ->Yaw x ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->
Yaw ep/\YkB ep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yb6 x ep bs tx msg fence first/\
Yj4 x ep/\YIr x ep log/\
exists ws item,YaC x ws item/\YaC ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
pose proof State as(_&_&_&_& (hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits) &_).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YJ)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:Yaw ep/\Yj4 x ep/\YIr x ep log/\Yb6 x ep bs tx msg fence first).
{ destruct Parts as(Callee&High&Groups&Pass).
destruct(YicZ x ep bs pl rows n bo arr tx log buf msg fence first frames M(proj1 Bounds)Low Run
High Groups Pass H)as(A&B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(Y9k x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ split;[exact(Yce x ep Eq Links)|].
exact(conj(Ymx x ep Eq)(conj(pass_frame x ep log Eq)(Ya1 x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Fe Links)Bounds
(Y79 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_&LastLinks&High&Move&Groups).
split;[exact(Yce last ep Fl LastLinks)|].
split;[|split].
- exact(Yoy x e ep(Ymx x e Fe)(Yoy e last ep High(Ymx last ep Fl))).
- apply(Yeta x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold Yo in*;
rewrite(f_equal(@globals 64 F)Fe:globals e=globals x)in P;exact P)
(YetX x e log b len extra Fe G))as(Next&Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal(@memory 64 F)Fe:memory e=memory x)].
- exact(YeL x e ep _ _ _ _ _(Ya1 x e _ _ _ _ _ Fe)
(YeL e last ep _ _ _ _ _ Move(Ya1 last ep _ _ _ _ _ Fl))).
Qed.


Import QcZz QnJ QYs QFF.
Import HostMemory.
End Qca0.

Module Qca1.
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
Import lemmas.
Import alignment.
Import QcW Qas Qad Qcj.
Open Scope N_scope.

 
Lemma Yier {F}(s:state 64 F)bs tx msg fence first other top
(base extra:word 64->N->Prop):
YaU s bs tx msg fence first base ->
YaU s bs tx msg other top extra ->
YaU s bs tx msg fence first(fun b len=>base b len \/extra b len).
Proof.
intros(h&os&fs&ws&H&A&Cap&BT&TF&FM&MF&FH&B&T&O&R&W&Group&ND&Bounds)
(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wr&G&_&Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->YaB s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->YaB s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(YuE s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(YuE s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(YuE s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k[X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len[X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End Qca1.

Module Qca2.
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
Import lemmas.
Import alignment.
Import QaA Ql7 QhF QBA Qar QY QT Qks QU Qcc Qan QaC QDQ QaL Qe3 Qmb Qbv Qai QJ Qcd Qac Qfy QeW QcSt QcYk QcW Qb7 Qfc Qaa QN Qaq Qas QG Qaz QbO QdQ QcL QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yies input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists en after last frame msg te fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ych en/\
reached Ych en Yax after/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last/\
(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\
opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\YgX after msg te/\
Ydc after frame msg/\YfV after msg bs/\
(exists before returned out entry,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")out/\Yl before=Yl returned/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf entry/\
reached Ybf entry Ych en/\evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU after tx world item/\Ycd after world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ytb bs tx msg item/\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\
exists finish,YBD true after finish last(ValWord frame)) \/
exists u fin,reached Yax after Ycg u/\
evaluate(Ycg,u)=(Some(panSem.Return(ValWord frame)),fin) /\Yl last=Yl fin/\
YaU u bs tx msg fence first
(Ymo world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\
YbU u tx world item/\Ycd u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(YibE input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en&after&last&frame&msg&te&fence&first&En&At&Ret&Time&Names&Layout&Packet&
Link&Empty&_&Handle&Input&Caller&tx&log&buf&Bound&Log&Buf&world&item&Work&OriginCache&
Cached&Pl&Gaps&Group&Records&Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
 
refine(YiNR input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)
D Sys(Yn _ _ _ _ _ _ En At)Prior Saved _ Time Layout Link Empty Input Handle Group
(conj Lo Bound)ltac:(lia) (proj1(proj1 Cat))Work Cached Pl _(Prefix _ _)Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qca2.

Module Qca3.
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
Import QaA Qc5l Ql7 Q8T Qar QT QU Qcc Qan QbY QaF QbnL QaL Qcm Qai Qeh Q5q Qaf QbnM QJ QaV QeW Qca1 QcT4 Qia Qca2 QcW Qb7 Qfc Qcy Qaa QN Qb4y QG Qaz Q0f QVA Qbm6 Qac QcM QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yiet input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
(exists tailfin final rv,
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
evaluate(driver,head)=(Some(panSem.Return rv),final) /\Yl tailfin=Yl final) /\
(forall packet:word 64,w2n tx<=w2n packet ->YgyJ head packet) /\
(exists w q,YaC sys w q/\YbU head tx w q) /\
forall address,YF4 head tx log address ->Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as C.
destruct(Yies input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en&other&last&frame&m&te&lower0&top&En&Child&Ret&Time& (_&M) &Layout&Packet&
Link&Empty&Handle&Input&Caller&tx0&log0&buf0&Bound&J&Buf&world&item&Work&OriginCache&
Cached&Pl&Gaps&Tables&Records&Cases).
assert(other=after).
{ apply(YMV sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(Yqm other)).
- exact(Yn _ _ _ _ _ _ Tail(Yqm after)). }
subst other;unfold Ya in M,Msg;rewrite Msg in M;injection M as<-.
rewrite Log in J;injection J as<-.
destruct Cases as[(Fail&_)|(u&z&Launch&Body&Back&Own&W&P)].
{ destruct(YhXH after head(YP _ _ C _ _ Tail)(Yn _ _ _ _ _ _ At Head))as(post&Prepared).
destruct(Yh0p after post(YP _ _ C _ _ Tail)Prepared)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yh0n sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof Own as(_&_&_&_&_&_&_&_&_&_&_&_&_&T0&_).
rewrite Ts in T0;injection T0 as<-.
assert(Cover:YaU launch bs tx msg fence first
(Ymo world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
{ apply(Yier launch bs tx msg fence first lower0 top _ _ Group).
exact(YAL launch bs tx msg lower0 top _(YnP world item)(fun _ _ R=>or_intror R)Own). }
assert(U:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)
by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(YiNf input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item
D U S(Yn _ _ _ _ _ _ Sys Site)Tm Active Cover Quiet P W Call Base(conj Lo Bound)Records
(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h&final&out&Visit&Drive&End&CHead&Storage).
pose proof(YWM sys h head C(Yn _ _ _ _ _ _ Site Visit)(Yn _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(YgyK head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.

Theorem Yieu input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
YF4 head tx log address ->Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(Yiet input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head)))address Seed Root Fields ev rec tail Chain).
Qed.
End Qca3.

Module Qca4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaA Qc5l QbV QBA Qar QY QT Qah Qks Qcc QMK Q5r Qan QaF Qb4u QcTN QbnL QaL Qa8 Qe3 Qmb Qai Qf8 Q49 Qeh Qaf QbnM QJ QaV Qag QcTP Qb7 Qfc Qaa QN Qb4y QG QVA Qac Qdk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key(strlit "ts")YeZ6 Yax=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yiev input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached Ycg launch driver head ->
(forall msg te buf fence first,opened_child_layout after child ->Yj after child 112=Word msg ->
YgX after msg te ->YcV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YfV after msg bs ->Ydc after child msg ->
w2n YG<=w2n bs ->Yaj bs tx ->
forall depth dispatch ended v,reached preparation after YaY depth ->
Yy depth=Yy after ->reached YaY depth YaI dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJI dispatch ended tx) ->
exists address,YF4 head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ M _ _ Sys)as C.
pose proof(YP _ _ C _ _ Tail)as A.
destruct(YiOk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process&other&last&frame&msg&te&tx0&log0&buf&address&fence&first&En&Child&Ret&
Layout&Link&Empty&Tables&Inputs&Handle&Fields&Floor&Order).
assert(other=after).
{ apply(YMV sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(Yqm other)).
- exact(Yn _ _ _ _ _ _ Tail(Yqm after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec&Cur&Gap).
destruct(Yedt after last _ rec A Cur Ret)as[(r&failed&Fail)|(post&u&z&Prep&Launch&Body&_)].
{ destruct(YhXH after head A(Yn _ _ _ _ _ _ At Head))as(q&Hit).
destruct(Yh0p after q A Hit)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yh0n sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yak _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_&_&_&J0&_).
rewrite(proj1(YRI start out after sys _ _ M Out(Yn _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as<-.
assert(Time:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(YiOm input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link
Empty Tables Fields(Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End Qca4.

Module Qca5.
Import Qee Q5S Qdr QuM.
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
Import QaA QcM Q8T QbV Qar QT QU Qcc QkA Qbe QaF QaC QbB Qa4 QaL Qcm Qai Qeh QJ QaV Qac QtQ Qfy QeW QcTT Qca0 Qiv QqW Qie Qca3 Qca4 Qb7 Qfc Qcy Qaa QN Qb4y QG Qaz Qct Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yiew input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YF launch child ->YjL launch child ->
YcV launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycg launch driver head ->
w2n cell+8<=w2n bs ->
Yne head ->Y3Q head ->YIg head ->
w2n log+QaC.YJ<=w2n tx/\
(lower<=clock head ->Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
assert(Seed:exists address,YF4 head tx log address).
{ refine(Yiev input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_).
intros depth dispatch ended v.
exact(YiOu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address&Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))as Visit.
assert(U1:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(YiRo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Visit U1 P1 ltac:(lia)Root Place Fields
(Yieu input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End Qca5.

Module Qca6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import Qe7 QcM QfY Qbld QaJ Qc4 QaX Qbe Qb4 Qak QbB Qa4 QaL QaE Qcu QJ Qac QcVX QcYv Qiv QtO Qie QpL QcWS QN Qas QG Qat Qad Qk6 Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem Yiex(Live:S->Prop):
YiZk start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
Yibl start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean&Op).
split.
- intro C;destruct(Clean C)as(Store&Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store&Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End Qca6.

Module Qca7.
Import Qq8.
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
Import Qir QcM Qbm6 Qbld Qah QaX Qbe QcO QbB Qa4 QQ Qab QpL QN Qaq Qas Qad QcTl QeW QfJ QcL Qb9 Qfi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qs9 QGv Qw7 Qpf.

Lemma Yiey bs buf item(arr:word 64):
88<=w2n bs ->w2n bs<=w2n arr ->YiV bs buf item ->
forall p k,YdG(Ydz arr)item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k(Seg&High).
specialize(Gap p k Seg);pose proof(YiPv arr ltac:(lia));lia.
Qed.

 
Theorem Yiez(start sys head:S)lower bs arr tx packet(buf:word 64):
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
YdV start sys bs arr ->
(forall h w q,Yo sys h ->YbU sys h w q ->YiV bs buf q) ->
(exists w q,YaC sys w q/\YbU head tx w q) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
exists ws item,YaC x ws item) ->
YiPm head lower packet ->
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
forall ws item,YaC x ws item ->Ym8 bs arr tx packet item/\YiV bs buf item.
Proof.
intros M Low Ord Arr Before After(h&w&q&H&Work&Cache&Placed&Layout)Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:YdV start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(YiPp start sys head lower bs base tx packet M Low ltac:(lia)ltac:(lia)After
Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End Qca7.

Module Qrz.
Import QlB QlG Q8v Qee Q5S Qdr QpL QcZv QAb QzO QH7 QBE QuM Qq8 QnJ QYs.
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
Import QaA Qb6 Q8T QbV Qar QT QU QdC Qcc QkA Qan Qbe Qaj QbB Qa4 QQ QaL Qai Qeh QJ Qfy QeW Qca5 Qca6 QcYv Qsv Qov Qjf Qiv Qe4 QqW QtO QcVE Qtx Qj1 Qb7 Qfc Qcy Qaa QaI QaR QN QG Qaz QbO Qct QfA Qq6 QbM QaF Qac Qia Qmq QaC Qab QuV Qm7 QrG Qie Qs9 QcM QcZz Qca7 QcL Qad Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yif0 input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
Ykb head lower Live ->
Yi4 head msg owns ->
(forall x,reached driver head Yca x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
YqB start lower ->YZk start lower ->
YiLN head lower bs tx msg fence first Live ->
Ygi start(high+1) ->YvN start high ->
Y99 start head lower bs tx msg fence first Live/\
YiUT head(lower+1)Live/\
Yibl start head lower bs pl rows n bo arr tx log buf msg fence first Live/\
YiZk start head lower bs pl rows n bo arr tx log buf msg fence first Live/\
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Packets:Y99 start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:YiUT head(lower+1)Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,ActiveAt.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in ActiveAt;injection ActiveAt as<-;exact Buf. }
pose proof(Yiar input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(YiZm input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site(N.le_refl _)U P Bound Geo Front Query Journal Tables(fun x H O T=>Heads x H O ltac:(unfold lower;lia))Light LaunchReady Regions Actions)as Main.
pose proof(Yiex start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(Yibm start head lower bs pl rows n bo arr tx log buf msg fence first Live
M Fuel Buff Writers)as(Rest&Move).
pose proof(YiUR input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End Qrz.

Module QqX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid BBCopy QWf Qtj Qnp QbS2 Qtk Qi4 Qhl Qga QDf QCN QoP QbSQ Qtg Qar QY QT Qke Qau Qet Qan Qff QcA QaJ Qc4 QaX Qbe Qb4 QaF Qn5 QcO QaC QbB Qa4 QQ QaL QbP Qcm Qbm Qab Qkz Qai QaE QJ Qac Qag Qlq Qjf Qiv QlZ Qaa QN QG Qat Qd8 Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate.

Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yif1(start head:S)lower(Inv Extra:S->Prop) (pending:S->S->N->Prop):=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->
YqX head(clock y) ->Extra x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
pending(dec_clock x)y j ->YBs y base/\YEx x y credit.

Theorem Yif2 input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n tx ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yif1 start head lower Inv Active(fun s t j=>YgGM s t j bs tx) ->
YieZ start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank&Keys) & (Full&Floors&Owner&Order) &Target&J).
destruct(Yia start x bs tx msg fence first Full Floors Owner)as((_&C) &_).
destruct(J Prefix Lx(dec_clock x)eq_refl)as(Tables&_&_&_&Warm&Core&_).
pose proof(Yh7 _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(Yae _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->YBs y base/\YEx x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgGL _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).

refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YjU(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YV(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YgGJ input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower
D M Base Sys(Yn _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
}
assert(Other:YgGA(dec_clock x)y j bs tx ->YBs y base/\YEx x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In&Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgGF _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).

refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
pose proof(f_equal(@Yy _)Frame)as Eq.
pose proof(Yhg x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yen x en ev Eq Buf)as Ben.
assert(Aen:Y8 en)by(change(Y8(Yl en));rewrite Frame;exact Arena).
pose proof(proj1(YqA x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(YuG en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32&H64&Limit&_).
exact(YgEW start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)
Nest Xen Ben Aen(Ybp _ _ _)H64 Limit ltac:(change(Ydy(Yl en)ev);rewrite Frame;exact Aligned)Call).
}
destruct(classical_dec(YbS(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(YgG1(dec_clock x)y j bs tx))as[Rest|Hit].
+clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(YRg op))))as[(op&Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as<-;exact(No(ex_intro _ h H)). }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).

refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yji x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YjU(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YV(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(YqA x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(YgG9 op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D M Sys(Yn _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yen x en ev(f_equal(@Yy _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))
Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(Ydy(Yl en)ev);rewrite Frame;exact Aligned)).
+pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as<-;contradiction. }
pose proof(Yn _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).

refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yji x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YF x a)by(change(YF(Yl x)a);rewrite<-Frame;exact A).
destruct(Ready a Ax)as(cm&target&Lim&Ptr&Tgt&Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yj;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(YgFo input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl)))
(YjU(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))
Sponge U P Fee Call ltac:(lia)ltac:(change(Ydy(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QqX.

Module Qvj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qnp Qo3 Qi4 Qga QDf QoP QbMN Qrf Qtg Qdg Qar QT QaJ Qc4 QaX Qbe Qb4 Qak QaF QcO QbB Qa4 QQ QaL Qcm Qbm Qai QaE Qcu QJ Qac Qaa QN Qi5 QG Qat Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import QsA Qhl QqX Qjf Qiv Qie Qia Qau Qfy Qkz QGb.

Theorem Yif3 input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
(forall cut,lower<=cut ->YqX head cut ->
forall x,live_history Inv head x ->Yao Yar x=true ->cut<clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
Yif1 start head lower Inv Active(fun s t j=>YgGQ s t j bs tx) ->
Yif1 start head lower Inv Active(fun s t j=>YgGM s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(Yae _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_&_&_&_&Warm&_).
refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
assert(Iter:reached main sys YV(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YgFr input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower
D M Base Sys(Yn _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P
_ Fe Call).
pose proof(Cache(clock y)ltac:(lia)Past x Hist On ltac:(lia)ev rec tail Cs)as Stored.
pose proof(proj1(Yh2 bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(YmF input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Caller Owner Kb)
as(_&ws&item&_&Workspaces&_&_&_&CacheEn&Apart).
exists ws,item;exact(conj Workspaces(conj Apart(YcK en(Yl en)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl CacheEn))).
Qed.
End Qvj.

Module Qca8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QY QT QWS QNW Qd3 Qfb Qb3 Qvz QaJ QZ Qap QbU QaF QbM Qaj QbNG QEe Qh3 QaU QpP QbNF Qkb Qsu QcJu QcJv QQ QbT Qab QdW QJ Qac Qag QhT Qaa QN Qa2 QG Qba Qgn Qaz Qby QcJs.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yif4 {F}(s h t:state 64 F)ev rec kb bs lower r:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YhzQ s h ev rec lower ->
qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->qbb s ev rec t/\spendable t ev<=spendable h ev/\
(forall w,YKi ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x/\spendable x ev<=spendable h ev/\
(forall w,YKi ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(YEc opcode h P YMN YgKI M _ _ _ YgKJ r t(conj Live(conj(N.le_refl _) (fun _ _ _=>eq_refl)))Run _).
- intros x y Mx Eq D B(Q&Old&Protected);split;[exact(Ypa s x y ev rec Eq Q)|].
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L(Q&Old&Protected)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(Ypa s x z ev rec(Yf5 _ NoCalls q Read x z o(Yc2 _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(YhzD x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Yh7x h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(Yh7x h x z ev q o w(proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(YML x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Q&Old&Protected)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKI in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(Ypa s x z ev rec Eq Q)|unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(YgUs x z ev f args body ls rt o Mx Fr(proj1(proj1(proj1(proj1 Q))))Gas En Body Flow w Away). }
exact(N.le_trans _ _ _(Yh7w x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply Ymc in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YVm opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
*exact(Yfz8 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
*exact(YfzM opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgKL f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z/\memory z addr=memory x addr).
{ intros addr A.
pose proof(YcD x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(YwS guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G&Words).
split;[|apply Words;right;lia].
refine(YBZ s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)(proj1 Mx) (All _ _ At)
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
split;[|apply Words;right;lia].
refine(YBZ s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G&Words).
exact(conj(YBZ s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(YML x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good||contradiction.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yif5 input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->
(YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) /\
(forall w,YKi ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->
YeC ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YhzU input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Handler:forall h z r,reached YA s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yaf r ->
qbb s ev rec z/\spendable z ev<=spendable h ev/\
(forall w,YKi ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(Yif4 s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylp input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(YCv s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk.
}
split.
- refine(Yh7t YA s s t ev rec(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q&Pay&_).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(YhXd YA s s t ev rec w(reached_root _ _)Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q&_&Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End Qca8.

Module QuK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qnp Qo3 Qi4 Qga QDf QoP QbMN Qrf Qtg Qdg Qar QT QaJ Qc4 QaX Qbe Qb4 Qak QaF QcO QbB Qa4 QQ QaL Qcm Qbm Qai QaE Qcu QJ Qac Qaa QN Qi5 QG Qat Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import QsA Qhl QqX Qjf Qiv Qie Qia Qau Qfy Qkz QGb.

Import Qab QnY BBPc QfY QbrK Qj8 Qe4 Q1q QdD Qru Qca8 Qb3 QbM.
Import ListNotations.

Definition Yif6(s t:state 64 HostMemory.HostMemory)j bs tx:=
YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
~Yuc s b/\ ~YtV s b/\
List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Theorem Yif7 input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
Yb1 start lower ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yif1 start head lower Inv Active(fun s t j=>Yif6 s t j bs tx) ->
Yif1 start head lower Inv Active(fun s t j=>YgGQ s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[YgGP List.In]in In;cbn[List.In];intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Root Loop)as At.
destruct(YeQ x On)as(w&G&Pos&Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_&_&_&_&Warm&_).
assert(Inside:reached driver head YV(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg6b _ head(dec_clock x)y C Inside Run)
as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
assert(NoPrice:~YeJ a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi0d b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)Yfw)by(rewrite Code;cbn[Yfw List.In];do 6 right;left;reflexivity).
pose proof(YBg(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Yn _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yh7r start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
change(en=a)in Exact;subst en.
assert(Memory:YwT(lower+1)a ev rec)by(exact(Cells ev rec(proj1 A)Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(Yif5 input ctxt s0 k a u ev rec(lower+1)D Caller Fe Call ltac:(lia) (proj1 A)_ Fr Gap _).
- change(Yad(Yl a)ev);rewrite Frame;exact Buf.
- exact(Yhzd input ctxt s0 k a ev rec(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Caller(proj1 A)Fr L Memory).
Qed.
End QuK.

Module Qvi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QT QbM.

Import QoP QbrC QsA Qbr4 Qhh QkP QbVy Qm5 QwN Qpd Qee.

Import Qcu Qi5 QqX QuK Qjf Qiv QlZ QkC Qj1 Qmh Qkt QaR Qkz Qid QDf.

Definition Yif8(s t:state 64 HostMemory.HostMemory)j:=
YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
~Yuc s b/\ ~YtV s b/\
List.In(w2n b)[240;241;242;244;245;250;255]).

Theorem Yif9 input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi4 head msg owns ->
(forall x,Inv x ->Y7 x bs tx msg fence first owns) ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yif1 start head lower Inv Active Yif8 ->
Yif1 start head lower Inv Active(fun s t j=>Yif6 s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank&Keys) & (Full&Floors&Owner&Order0) &Targets&J).
destruct(Yia start x bs tx msg fence first Full Floors Owner)as((_&C) &_).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Prefix))as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
destruct(YeQ x On)as(w&G&Pos&Tick).
refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yji x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(J Prefix Lx en Frame)as(T&Sponge&_&_& (child&r&aa&ak&Fr&Small&Gap&St&L) &Core&Links&_).
pose proof(Yh7 _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query(Tables x Lx)
(Yt8 head bs msg x ev rec tail(proj1 Targets)Cs Missing)). }
destruct(Target)as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Ycb en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YRA x en bs tx msg fence first target _ A).
apply(Yuy x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(Yfr input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite<-Code in Fe.
exact(Yh7d input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)
ltac:(unfold Yj;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix)Sponge U P Fe Call ltac:(lia)ltac:(change(Ydy(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qvi.

Module Q60.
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
Import QjA QbYM QbrV Qbr6 QDo QbrU QbXI QbYx QbYI QbXZ QbhQ QbhS Qef QHg QbhV QY QT QgA Qan QaJ QZ QfN QaF QbM Qaj QcL4 QwN QaU QbEK QjT QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qaa QN QdF Qa2 QG Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YifA input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YjH s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
spendable t ev<=spendable h ev/\Yj t ev 32=Yj h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh8G input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgUz input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi33 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygpe h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(Yh8E h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YifB input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yvt s ev rec ->Yad s ev ->
(YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
Yj t ev 32=Yj s ev 32/\Yeb s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(Yi37 input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as
(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart).
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(YifA input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(YaM _ _ _(proj1 Live))as((Fr&Gap&_) &_).

split.
- refine(Yh7Y 255(or_intror(or_introl eq_refl))YA s s t ev rec St(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached YA s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yl s)ev);rewrite<-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+refine(proj2(YgQt 255(or_intror(or_introl eq_refl))YA s s t ev rec(ev+n2w 32)%w St(reached_root _ _)Fetch Ms Fr Gap _ _ Run)).
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*intros h y r Hit Eq Eval Good.
change(reached YA s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yj y ev 32=Yj(Yl s)ev 32);rewrite<-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+exact(proj2(proj1 Saved)).
Qed.
End Q60.

Module QpS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY BBPc QjA Q6Y Qto QfY Qef QT QaJ Qc4 QaX Qb4 Qak QbM QcO QjT QQ QaL QbP Qcm Qbm Qab Qai QaE Qcu QJ Qac Qag Q60 QqX Qvi Qjf Q1q Qe4 QdD Qaa QN QdF Qi5 QG Qat.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.

Lemma YifC(s t:state 64 HostMemory.HostMemory)ev rec:
Yl t=Yl s ->Yvt s ev rec ->Yvt t ev rec.
Proof.
intros Eq(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart).
exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b.
destruct(Yf6 s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
as(N& (X&Res&_) &Rest).
split;[exact(conj N(conj(conj X(conj Res(fun _ _=>eq_refl)))Rest))|].
split;[exact(YfT bs tx msg fence first s t ev Eq Loc)|].
split;[exact(Yel s t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)|].
split;[now rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)|].
split;[exact(Ysy s t bs tx msg fence first ev Eq Log)|].
change(YTf(Yl t)ev tail);rewrite Eq;exact Apart.
Qed.

Definition YifD(s t:state 64 HostMemory.HostMemory)j:=
YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
~Yuc s b/\ ~YtV s b/\
List.In(w2n b)[240;241;242;244;245;250]).

Theorem YifE input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yif1 start head lower Inv Active YifD ->
Yif1 start head lower Inv Active Yif8.
Proof.
intros D start main M Sys Path U P Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=255))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Root Loop)as At.
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Inside:reached driver head YV(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg6b _ head(dec_clock x)y C Inside Run)
as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
assert(NoPrice:~YeJ a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi0d b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)Yfw)by(rewrite Code;cbn[Yfw List.In];do 19 right;left;reflexivity).
pose proof(YBg(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof(proj1(proj2(proj2 Light)))as Writes.
pose proof(Yn _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yh8J start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Fields:Yvt en ev rec).
{ apply(YifC a en ev rec Frame).
exact(Cells ev rec Live Fr Gap). }
unfold w2w in Fe;rewrite Code in Fe.
refine(YifB input ctxt s0 k en u ev rec lower D U P Caller Fe Call ltac:(lia)Fields _).
change(Yad(Yl en)ev);rewrite Frame;exact Buf.
Qed.
End QpS.

Module Qca9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QbsD QDf QbsV QbsW QbsE QbsA Que QJs QY QT Qff QZ Qap QbU QaU QqH QpW QaN Qyx QQ QjE Qa5w Qe8 QVz Qaf Qao QJ Qag Qk5 QN Qba Qgn QNd Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YifF(h:S)f0 ev rec:=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
YN site f args ->reached(YdK(Yh f0))h site x ->
rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:YifF h f0 ev rec.

Local Definition running(limit:N)(y:S):=YlT s ev rec y/\spendable y ev<=limit.
Local Lemma moved limit y z:Yy z=Yy y ->running limit y ->running limit z.
Proof.
intros E(V&Y);split;[exact(YHv s y z ev rec E V)|].
unfold spendable,Ybi,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:middle_calls f=true ->
forall site y args b ls rt z val,YN site f args ->
reached(YdK(Yh f0))h site y ->running limit y ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V&Y)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank&Bf&Ga) &Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
+split.
*split;[exact(Yj7 _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Yvs _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
*exact(proj2(Yfgl _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+pose proof(Yh9j ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YdJx _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz&_) &Bz) &Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybi,Yj;rewrite !High by lia;exact Y].
split;[|exact(YrQ y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma YifG target x u p:
reached(YdK(Yh f0))h p x ->
caller_path Ytk target u p x ->prefix_gas Ytk middle_calls p=true ->
YlT s ev rec x ->YlT s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(prefix_price_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yy _)E)).
- exact(price_step _).
Qed.

Lemma YifH err x u p:
reached(YdK(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free YeH)YhAM p=true ->
YlT s ev rec x ->YlT s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yy z=Yy y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(YhAQ I _ _ _ YhAM _ _(proj1 M) (evm_free YeH) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yy _)E)).
- intros f Name.
unfold YhAM in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+exact(price_step _ f Name).
+intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbg.arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YP _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNC(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+exfalso;exact(Yjw(b,set_locals ls(dec_clock y))Cy(YrU y f args b ls rt Cy Enter(YhAO f Name Other))_ _ Body val eq_refl).
Qed.
End Pricing.
End Qca9.

Module QcaA.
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

Import Qb8 QT Qb3 QaJ Qap QbU Qf5 QbM Qaj QcM6 Qrk QQ QjE Qab Qai QJ Qac Qca9 QcRd Qaa QaI QN QG QEw QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YifI input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
YifF h(Yaz op)ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yh5 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7j input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args x p ls rt val z KindW Here At Ix Enter Eval.
assert(W:Ydr YhW f=true)by(destruct KindW as[->|[->| ->]];reflexivity).
assert(Ne:f<>strlit "extend_memory")by(destruct KindW as[->|[->| ->]];discriminate).
exact(YiKz input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At Ix Enter Eval Logic.I).
Qed.
End QcaA.

Module QcaB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsU QbsB QbsC QbsD Qbs9 Qbs2 Qbr9 QbsV QbsH QbsA QbsI QjP Qaw1 QyK QT Qb3 Qff Qap Qbr QaF Qf5 QbM QqH QaN QQ Qa5w Qe8 QeF Qab QJ Qac Qag Qca9 Qk5 QN Qgn Qa53 QNd QRT QRd Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YifJ(s:S)h op ev rec x:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdK body in
(op=244 \/op=250) ->Yl h=Yl s ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifF h f0 ev rec ->
Ydy s ev ->
caller_path Ytk(request_site(YNQ body))x body h ->
YlT s ev rec x/\spendable x ev+100<=spendable s ev.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>Yg6 p||Ytk p) []body=Some(request_site(YNQ body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh9z _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>Ytk p||Yao7 p) []pre=Some(Y2d(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ P A eq_refl)as(u&Early&Rest).
assert(Pre:prefix_gas Yao7 Yh9k pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh9G(Yh9g ev) (Yh9h ev) (Yh9i ev)_ _ _
(fun f=>Yh9l(before_mark Yao7 pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu&I).
change(spendable u ev<=spendable(Yl h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y3A(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y3A p||Yao7 p) []pre=Some(Y2d(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>Ytk p||Y3A p) []pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Ytk(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ P B Off)as(v&Init&Walk).
destruct(YTR _ _ _ _ _ _ _ Init A2 eq_refl)as(w&Entry&Debit).
assert(u=w)by exact(YYB _ _ _ _ _ _ Early Entry);subst w.
pose proof(YhA0 u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
assert(Check:prefix_gas Ytk middle_calls(after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Yh9x _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:YlT s ev rec v).
{ apply(YHv s y v ev rec(f_equal(@Yy _)(eq_sym Same))).
refine(Yh9r h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YHv s s h ev rec(f_equal(@Yy _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
destruct(YifG s h f0 ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(End&J).
split;[exact End|lia].
Qed.

Lemma YifK(s:S)h op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdK body in
(op=244 \/op=250) ->Yl h=Yl s ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifF h f0 ev rec ->
Ydy s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Yra s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:YlT s ev rec h).
{ apply(YHv s s h ev rec(f_equal(@Yy _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YlT s ev rec z ->spendable z ev<=spendable h ev ->Yra s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y3A[]pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yj3 Ypt(effect_function Yh9n 5)(Yh9m f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh9q _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(YhAL h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(YjO _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yh9x _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:YlT s ev rec v).
{ apply(YHv s y v ev rec(f_equal(@Yy _)(eq_sym Same))).
exact(Yh9r h y s ev rec f0 Kind Mh Fr Gap Start Eval). }
destruct(YifH s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body(YhAN f0 Kind)V)as(Keep&J).
change(Yra s(Yl t)ev rec);rewrite Exit;apply(Final last).
+exact Keep.
+transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite<-Same.
exact(YhAL h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End QcaB.

Module QcaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsD Qbsd Qbsw Qbr9 Qbr8 QTH QbsP QbsT Qbsc QT Qb3 Qff Qap Qf5 QbM Qaj QaN QQ Qab Qai QfW QJ Qac Qca9 QcaB Qaa QN QG Qgn QNd Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YifL input ctxt s0 k sys lower(s h:S)op t ret ev rec:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->
Yl h=Yl s ->evaluate(body,h)=(ret,t) ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifF h f0 ev rec ->Ydy s ev ->
match ret with
|Some(panSem.Return _) =>Yl5 s t ev rec
|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yra s t ev rec
|_=>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Price:forall x,caller_path Ytk(request_site(YNQ body))x body h ->
YlT s ev rec x/\spendable x ev+2<=spendable s ev).
{ intros x Path.
destruct(YifJ s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(View&Fee).
split;[exact View|lia]. }
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- refine(YhAC start s h t op ev rec value Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(Yn _ _ _ _ _ _ Hit Path)as At.
pose proof(Yn _ _ _ _ _ _ Sys At)as Reach.
pose proof(Yv4 input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Ywc _ _ _ _ At)))as Ga.
destruct(YhAZ s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)
as(u&fin&rv&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(Yl5 s(Yl mid)ev rec);rewrite Same.
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(Yn _ _ _ _ _ _ Sys R)as Ru.
pose proof(YhAc input ctxt s0 k lower u D U P Ru(N.le_trans _ _ _ Time(Ywc _ _ _ _ R)))as Gu.
exact(YhBE input ctxt s0 k s u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl(Transfer Quiet))Seen Al Paid).
- intros ->.
refine(YhAJ start s h t op ev rec err Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _ _).
+intros en Site.
pose proof(Yn _ _ _ _ _ _ Hit Site)as R.
exact(Yv4 input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(Ywc _ _ _ _ R))).
+exact(YifK s h op ev rec t err Op H Buf Arena Mx Fr Gap St W Len).
Qed.
End QcaC.

Module QuH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QT QbM.

Import QoP QbrC QsA Qbr4 Qhh QkP QbVy Qm5 QwN Qpd Qee.

Import Qcu Qi5 QqX QuK Qjf Qiv QlZ QkC Qj1 Qmh Qkt QaR Qkz Qid QDf.

Import QpS QcaA QcaC QbrA Qbr8 Qbr9 Quq QnI.
Definition YifM(s t:state 64 HostMemory.HostMemory)j:=
YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
~Yuc s b/\ ~YtV s b/\
List.In(w2n b)[240;241;242;245]).

Theorem YifN input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yif1 start head lower Inv Active YifM ->
Yif1 start head lower Inv Active YifD.
Proof.
intros D start main M Sys Path TimeSys U P Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=244 \/w2n b=250))as[Kind|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Prefix))as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
destruct(YeQ x On)as(w&G&Pos&Tick).
refine(Yh7b start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch In _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
destruct(proj2(proj2(proj2 Heads))Prefix Lx en Frame)as(T&_&_&_& (child&cur&aa&ak&Fr&Small&Gap&St&L) &Core&_).
pose proof(Yh7 _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
assert(Ex:Yay en ev rec)by(change(Yay(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YCf en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(Yk5 input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Caller Ix)as Layout.
assert(Buf:Yad en ev)by(change(Yad(Yl en)ev);now rewrite Frame).
assert(Ga:Y8 en)by(change(Y8(Yl en));now rewrite Frame).
pose proof(YifI input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H)as Writers.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Disp.
exact(YifL input ctxt s0 k sys lower en h(w2n b)z r ev rec D Sys
(Yn _ _ _ _ _ _ Disp Hit)U P TimeSys Kind H Body Buf Ga(path_mapped _ _ _ _ M Caller)Fr Gap Ex Writers
ltac:(change(Ydy(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QuH.

Module QcaD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QbsD QDf QbsA QbrM QbtQ QbtR Qbt2 Qbt3 Que QxQ QJs QY QT Qff QZ Qap QbU Qbr Qh3 QaU QT3 QqH QbNF QpW QaN Qyx QQ QjE Qe8 Qab QVz Q3O Qaf Qao QJ Qag QN Qba Qgn Qa9d QNd Qam Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YifO(h:S)f0 ev rec:=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->
YN site f args ->reached(before_mark YbX(Yh f0))h site x ->
rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:YifO h f0 ev rec.

Local Definition running(limit:N)(y:S):=YlT s ev rec y/\spendable y ev<=limit.
Local Lemma moved limit y z:Yy z=Yy y ->running limit y ->running limit z.
Proof.
intros E(V&Y);split;[exact(YHv s y z ev rec E V)|].
unfold spendable,Ybi,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:YhBR f=true ->
forall site y args b ls rt z val,YN site f args ->
reached(before_mark YbX(Yh f0))h site y ->running limit y ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V&Y)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank&Bf&Ga) &Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
+split.
*split;[exact(Yj7 _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Yvs _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
*exact(proj2(Yfgl _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+pose proof(Yh9j ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YdJx _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
{ assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1 Sx))as Ev.
split.
- split.
+exact(Yfz7 _ h s ev rec site args M Fr Gap Here y b ls rt _ z At(conj Bank(conj Bf Ga))Enter Body Good).
+refine(YrQ y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 My)QT3.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yj;apply(YGl(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- exact(N.le_trans _ _ _(Yh7v y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y). }
destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz&_) &Bz) &Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybi,Yj;rewrite !High by lia;exact Y].
split;[|exact(YrQ y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma YifP target x u p:
reached(before_mark YbX(Yh f0))h p x ->
caller_path Ytk target u p x ->value_prefix Ytk YhBR p=true ->
YlT s ev rec x ->YlT s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(value_prefix_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yy _)E)).
- exact(price_step _).
Qed.

Lemma YifQ err x u p:
reached(before_mark YbX(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free YeH)YhCS p=true ->
YlT s ev rec x ->YlT s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yy z=Yy y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(YhCW I _ _ _ YhCS _ _(proj1 M) (evm_free YeH) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yy _)E)).
- intros f Name.
unfold YhCS in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+exact(price_step _ f Name).
+intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbg.arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YP _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNC(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
*pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter QT3.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbO8(set_locals ls(dec_clock y))z _ Cy Body)D B Iy).
*exfalso;exact(Yjw(b,set_locals ls(dec_clock y))Cy(YrU y f args b ls rt Cy Enter(YhCU f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Pricing.
End QcaD.

Module QcaE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsU QbsC QbsD Qbr9 Q0S QQ6 QbsH QbXt QTC Qx2 QbtS QbtQ Qbt3 Qbt9 Qar QxQ QjP QyK QT Qb3 Qff Qap Qbr QaF Qf5 QbM QaC QqH Qk3 QaN QQ Qe8 QeF QJ Qac Qag QN Qgn Qa53 QRT Qav QcaD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YifR(s h:S)op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=before_mark YbX body in
(op=241 \/op=242) ->Yl h=Yl s ->

Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifO h f0 ev rec ->
Ydy s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Yra s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:YlT s ev rec h).
{ apply(YHv s s h ev rec(f_equal(@Yy _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YlT s ev rec z ->spendable z ev<=spendable h ev ->Yra s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y3A[]pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yj3 Ypt(effect_function Yh9n 5)(YhBl f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh9q _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(YhAK h t _ ev _(YhBm f0 Kind)Mh Fr E Early eq_refl).
- destruct(YjO _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yh9x _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:YlT s ev rec v).
{ apply(YHv s y v ev rec(f_equal(@Yy _)(eq_sym Same))).
assert(Check:Yj3 Ypt(effect_function Yh9n 5)(YhBl f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh9q _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I). }
destruct(YifQ s h f0 ev rec Mh Fr Gap Writers err v last _
Site Body(YhCT f0 Kind)V)as(Keep&J).
change(Yra s(Yl t)ev rec);rewrite Exit;apply(Final last Keep).
transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite<-Same.
exact(YhAK h y _ ev _(YhBm f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End QcaE.

Module QcaF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsC QbsD QbdP Qbs9 QbeK Qbs6 Qbt7 QbtA Qbt2 Qbt3 Qbt8 Qbt4 Qbt9 Qbt6 Qch QxQ QnL QY QT Qb3 Qff Qap Qa51 Qbr QaF Qf5 QbM QaN QQ Qab QJ Qac Qag QcaD Qa55 Qaa QN Qba Qgn Qa53 QNd QRd Qav.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YifS(s:S) (site h:S)op ev rec target:
let body:=Yh(Yaz op)in
(op=241 \/op=242) ->YH ev ->caller_path YbX target site body h ->
Yl h=Yl s ->Yad s ev ->Y8 s ->mapped s ->
w2n rec+104<=w2n ev ->Yay s ev rec ->Ydy s ev ->
YifO h(Yaz op)ev rec ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yi6 a b c d) /\
eval site YG9=Some(ValWord gas) /\
caller_path YbX target site(YL0 body)rest/\
reached body h(YL0 body)rest/\YF rest ev/\
spendable rest ev+w2n gas+100+Yao1(Yi6 a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Gap St Len Writers.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark YbX body).
set(region:=YZD(op=?242)(after_access body)).
assert(Cut:prefix_target(fun p=>YbX p||Yao7 p) []body=Some region)
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ Path Cut eq_refl)as(entry&Early&Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(YhBv _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark YbX region=YZD(op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a&b&c&d&Val).
assert(Ready:YF entry ev/\spendable entry ev<=spendable h ev/\
((op=?242)=false ->YhBc entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(YhBu h entry ev _ a b c d Mh Fr E Val Access)as(A&L&T);auto.
- destruct(YhBs _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A&L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act&Initial&Prior).
pose proof(path_mapped _ _ _ _ Mh R)as M.
rename R into ToEntry.
clear Cut Early Form.
assert(Cut:prefix_target(fun p=>YbX p||Ytk p) []region=Some(YhBg(YNQ body)))
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ Rest Cut eq_refl)as(x&Early&After).
pose proof(YhBi _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark YbX region=YZD(op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target(fun p=>Ytk p||Y3A p) [] (YZD(op=?242)(after_access pre))=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Ytk(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:Y3A(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ P B Off)as(v&R&Middle).
pose proof(YhBj _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix Ytk YhBR(after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
assert(Price:caller_path Y3A(after_access pre)v pre h).
{ refine(YhBo _ _ _ _ _ _ _ _ Access _ eq_refl R).
unfold pre,body;destruct Kind as[->| ->];reflexivity. }
assert(V:YlT s ev rec v).
{ destruct(YfH _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YHv s z v ev rec(eq_sym Eq)).
refine(Yh9q _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity.
- refine(YHv s s h ev rec(f_equal(@Yy _)H)_).
exact(conj(conj(conj St(fun _ _=>eq_refl))(conj Buf Arena))Len). }
destruct(YifP s h(Yaz op)ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(L&Less).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Ex.
assert(Stable:preserves_to Ytk(strlit "value")region=true)
by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YhBh _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Keep&Same).
rewrite Value,Val in Keep.
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(YhBY u site op ev request _ target Kind Keep(path_mapped _ _ _ _ Mx Step)Fr Eu Req Walk)
as(gas&rest&Field&More&Rr&Er&Debit).
exists a,b,c,d,gas,rest;split.
{ rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val. }
refine(conj Field(conj More(conj(Yn _ _ _ _ _ _ ToEntry(Yn _ _ _ _ _ _ Visit(Yn _ _ _ _ _ _ Step Rr)))(conj Er _)))).
change(spendable entry ev<=spendable(Yl h)ev)in Initial;rewrite H in Initial.
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
eapply N.le_trans;[|exact Initial]. clear -Debit Eq Less Fee. lia.
Qed.
End QcaF.

Module QcaG.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qbg QbsD Qxg QbdS QPx QbdR Qch Qb1I QxQ QY QT Qap QaG Qak QaF Qf5 QaN QQ Qab Qao QJ Qa7 Qaa QN Qba Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Lemma YifT {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):
mapped next ->YH ev ->w2n rec+104<=w2n ev ->YF next ev ->YlT o ev rec next ->
caller_path YbX target u
(Dec(strlit "reservoir")One(Yba(strlit "ev")72)(Seq YgfD q))next ->
exists x,reached(Dec(strlit "reservoir")One(Yba(strlit "ev")72)(Seq YgfD q))next q x/\
caller_path YbX target u q x/\YlT o ev rec x/\spendable x ev=spendable next ev.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgfD,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
split;[refine(Yh9q YgfD st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]|destruct(YbH _ _ _ _ _ _(Ydx st _ ev 72 Ev)
(eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_&_&Keep);
unfold spendable,Ybi,Yj;rewrite !Keep by(intro Bad;apply Ydn in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity]
end.
Qed.

Definition YifU {F} op(h o:state 64 F)ev rec:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(YeA op)h ->sender_site site=true ->
YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
YlT o ev rec x ->YlT o ev rec z/\spendable z ev=spendable x ev.

Lemma YifV {F} op(h next u o:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->
YifU op h o ev rec ->
reached(Yh(Yaz op))h(Y4w op)next ->
YlT o ev rec next ->caller_path YbX target u(Y4w op)next ->
YlT o ev rec u/\spendable u ev=spendable next ev.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(YgfE op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YifT _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x&Site&Tail&Len&Pay).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YgfC _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgfF _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as(Same&Debit).
destruct(YfH _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(Yll _ _ _ _ At)C)).
pose proof(Ydk _(YbQ 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
split;[exact(YHv o z u ev rec(eq_trans(eq_sym Data)Back)Same)|].
rewrite<-Pay,<-Debit;unfold spendable,Ybi,Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QcaG.

Module QcaH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsC QbsD Qbs9 Qbt7 QbtE QbtD Qbt2 Qbt3 Qch QxQ QT Qb3 Qff Qap Qbr Qf5 QbM QaN QQ Qab QbdM QJ Qac Qag QcaD Qa55 QN Qa53 QNd QRd Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YifW(s h:S)op ev rec rest:
let f0:=Yaz op in
(op=241 \/op=242) ->Yl h=Yl s ->
Yad s ev ->Y8 s ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifO h f0 ev rec ->
Ydy s ev ->let body:=Yh f0 in reached body h(YL0 body)rest ->
YlT s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(Ydeu op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>YbX p||YqW p) []body=Some(YL0 body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhC1 _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark YbX body)in*.
assert(A:prefix_target(fun p=>YqW p||Y3A p) []pre=Some(after_access pre))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v&Price&More).
assert(B:prefix_target(fun p=>YqW p||Ytk p) [] (after_access pre)=Some(YhBg(YNQ pre)))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ More B eq_refl)as(x&Middle&EndPath).
assert(V:YlT s ev rec v).
{ destruct(YfH _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YHv s z v ev rec(eq_sym Eq)).
refine(Yh9q _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(YHv s s h ev rec(f_equal(@Yy _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix Ytk YhBR(after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(YifP s h f0 ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(Vx&_).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfH _ _ _ _ _ EndPath)as(y&Eval&Same).
apply(YHv s y rest ev rec(eq_sym Same)).
refine(Yh9q _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End QcaH.

Module QcaI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsD QbsL Qxg Qbs6 QbdR QbtE QxQ QnL Qka QY QT Qb3 Qff QZ Qap Qa51 Qf5 QbM Qtb Q9A Qa1 QaN QQ Qab Qao QJ Qac QcXT QcaD QcaF QcaG QcaH Qa55 Qaa QN QG Qba Qgn Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YifX(s h start:S)op ev rec site target:
let f0:=Yaz op in let body:=Yh f0 in
(op=241 \/op=242) ->Yl h=Yl s ->
Yad s ev ->Y8 s ->mapped start ->reached QG.entry_call start body h ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifO h f0 ev rec ->
(forall x node args,YN node(strlit "get_account")args ->
Y6w(YeA op)h x ev rec node(strlit "get_account")args) ->
Ydy s ev ->caller_path YbX target site body h ->
YlT s ev rec site/\
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(Yi6 a b c d) /\
eval site YG9=Some(ValWord gas) /\
spendable site ev+w2n gas+100+Yao1(Yi6 a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
destruct(YifS s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)
as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
pose proof(YifW s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:YL0 body=Seq(discard "extend_memory"[Y1E])(YhC2 body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YL0 body)rest)in R.
change(caller_path YbX target site(YL0 body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y0F _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(YhA5 start rest z s ev rec _ M0(Yn _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_&Vz&Down).
assert(Sh:YhC2 body=Y4w op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(YifU op h s ev rec)as Sender.
{ destruct(YifV op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V&Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St&Obs) &B&A) &L).
destruct(Getter x node args Here x p ls rt _ fin(cut_path_reaches _ _ _ _ _ Visit)
(conj(conj St(fun _ _=>eq_refl))(conj B A))Enter Run Logic.I)as(((Sf&_) &Bf&Ga) &Keep).
split.
2:{ unfold spendable,Ybi,Yj.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(YrQ x fin ev L _)).
- intros q I;rewrite<- (Obs q I);apply Keep.
destruct I as([(off&Low& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcaI.

Module QcaJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsD Qxg Qbr9 Qbr8 Q7r Qbs6 QbtK QbtO QxQ QnL QjP QY QT QU Qb3 Qff Qap Qa51 Qbr Qf5 QbM QJd QD5 QQ1 QaN QQ Qab Qao QJ Qac Qag QcXT QcaD QcaE QcaI QN QG Qba Qgn Qkl QRT Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YifY(s h start:S)op ev rec t r:
let f0:=Yaz op in let body:=Yh f0 in
(op=241 \/op=242) ->Yl h=Yl s ->
Yad s ev ->Y8 s ->mapped start ->reached QG.entry_call start body h ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifO h f0 ev rec ->
(forall x node args,YN node(strlit "get_account")args ->
Y6w(YeA op)h x ev rec node(strlit "get_account")args) ->
Ydy s ev ->
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YVq s t ev rec r \/
exists u target a b c d gas en mid,
caller_path YbX target u body h/\
FLOOKUP(locals u)(strlit "value")=Some(Yi6 a b c d) /\
eval u YG9=Some(ValWord gas) /\
reached body h Ybn en/\Yy en=Yy u/\
YEh u en/\Ya en(strlit "gas")gas/\YlT s ev rec en/\
spendable en ev+w2n gas+100+Yao1(Yi6 a b c d)<=spendable s ev/\
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target YbX[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YRq;exact(proj1 call_cut)|exists YRr;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark YbX body,h)=(r,t)) \/
exists u last,caller_path YbX target u body h/\reached body h target u/\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex& -> &Early)|(u&last&Path&Site&Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
exact(YifR s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YifX s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)
as(View&a&b&c&d&gas&Val&Field&Budget).
destruct(YhCQ s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)
as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;destruct Flow as[(v& ->)|(ex& ->)].
+change(Yl5 s(Yl t)ev rec);rewrite Exit;exact Done.
+change(Yra s(Yl t)ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybi,Yj;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End QcaJ.

Module QcaK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsd Qbsw Qbsr Qxg Qbr8 QbfK Qbsc QbtK Qch QT Qb3 Qff Qap Qf5 QbM Qaj QQ QbT Qab QcO0 Qai QfW Qao QJ Qac QcXT QcaD QcaJ Qaa QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YifZ input ctxt s0 k sys lower(s h:S)op ev rec t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
(op=241 \/op=242) ->Yl h=Yl s ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YifO h f0 ev rec ->
(forall x node args,YN node(strlit "get_account")args ->
Y6w(YeA op)h x ev rec node(strlit "get_account")args) ->
QcO0.paid_ready h f0 ->Ydy s ev ->let body:=Yh f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YVq s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YifY s h start op ev rec t r Op H Buffer Arena M(Yn _ _ _ _ _ _ Sys Handler)
Fr Gap Stack Writers Getter Len Run Flow)
as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg&
(((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Mg).
pose proof(Y2X _ _ _ _ _ _ Exec Hit Mg(eq_trans Data(eq_sym Mg))Addr
(Ready pre u target Exec Path Mg))as Rows.
pose proof(Yn _ _ _ _ _ _ Handler Hit)as At.
destruct(YhAZ s en mid ev rec gas(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))
Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)
as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(YhB4 en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(Yn _ _ _ _ _ _ At Site)as Entry.
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Ywc _ _ _ _ Entry))as Bound.
pose proof(YhAc input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(Yl5 s(Yl t)ev rec);rewrite Frame,Same.
exact(YhBE input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank
(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
End QcaK.

Module QcaL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qef Qb8 QT Qax Qb3 QaJ Qap QbU Qf5 QbM Qrk QQ QjE Q7g Qai Qao QJ Qac Q5w QcaD QaI QN QG QiE Qav.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yifa input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
YifO e(Yaz op)ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ
site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:Ydr YhW name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try(left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exact(YiYg x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End QcaL.

Module QcaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QbRQ Qjj BBCopy Qbr9 Qbr8 QbfC Qef QbtK Qdg Qka QT Qb3 Qff QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF Qf5 QbM Qaj QaM QO5 QcO QbB Qa4 QQ QbT QaL Qjo Qab QZs QcO0 Qkz Qai QaE QJ Qgr Qac Qe4 Q5w Qwn QcaK QcaL Qaa QN QjM QAu QG Qat QpI Qil QnI QtU Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma Yifb input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start(lower+1) ->YqB start(lower+1) ->YBk start(lower+1) ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->(lower+1)<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YA a ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ydy a ev ->Yl5 a u ev rec.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(YiBA _ _(YiBC _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcB bs tx msg fence first a ev)by exact(YfT bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(Ya0 a(n2w(w2n op))) ->paid_ready h(Yaz(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YX3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKf 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x pre addr Reg Key))
as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl a ->evaluate(Yh(Yaz(w2n op)),h)=(r,z) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YVq a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Hit))as Mhit.
refine(YifZ input ctxt s0 k sys lower a h(w2n op)ev rec z r D Sys
(Yn _ _ _ _ _ _ Disp Hit)U P TimeSys Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval Flow).
- exact(Yifa input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiYg o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA
(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
refine(Yh7a(w2n op)YA a a u ev rec Kind(reached_root _ _)
Fa(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End QcaM.

Module QcaN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qya QQQ QbeT QBd QbeS Qb6 QeE Qar QkY QY QT QU Qan QaJ QQ Qai QJ Qac QC7 Qaa QN Qaq QdF QG QEC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).

Theorem Yifc input ctxt s0 k d u(entry result:S)m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yh guestFn_start_child)entry ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->w2n YG<=w2n bs ->
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->
mapped entry ->Tables entry ->Key entry ca ->
Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->
Yj entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
YqE o ->evaluate(Yh guestFn_start_child,entry)=(o,result) ->
exists z last,Yl result=Yl last/\Y6Q entry z/\YYK entry z/\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z/\Key z ca/\Yb6 entry z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory entry a) /\
reached(Yh guestFn_start_child)entry YSN z/\evaluate(YSN,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(Yghn entry result m o(proj1 M)Cm Kind Flow EntryRun)
as(z&last&_&Cx&Init&Guard&Tail&Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in*.
assert(Path:reached YA d Yge x).
{ refine(Yn _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:Ya x(strlit "kind")(n2w 2)).
{ unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(Yge,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[Yge Yh guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z
D U P Site Path Run Time M
(Yel entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)
Jx Floor Cx Cell(Yb9 entry x _ _ _ _ _ _(Ya1 entry x _ _ _ _ _ eq_refl)K0)
Kx Ptr Pre)as(W&Tz&Kz&Hold&Keys&Hi).
exists z,last;refine(conj Exit(conj(Ygho _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _(conj W(conj Guard Tail))))))))).
exact(YeL entry x z _ _ _ _ _(Ya1 entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End QcaN.

Module QcaO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh QbeU Qya QBd QPc QB2 Qbr9 QBY Qef Qb6 QeE Qar QY Qgu QT QU QgA Qan Qff QaJ QZ QbF Qap Qbh QFs QaF Qaj Qkb QQ Qab Qai QAe QJ Qac QcaN Qaa QmS QN QdF QG Qba Qgn Qbi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).

Lemma Yifd input ctxt s0 k d u lower ev rec(a entry result:S)m sp fp sender ca bank gas o r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->
reached YA d(nonce_tail false)a ->
reached(nonce_tail false)a(Yh guestFn_start_child)entry ->
evaluate(Yh guestFn_start_child,entry)=(r,result) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
Ya entry(strlit "kind")(n2w 2) ->YiP entry YfD ->
Ya entry(strlit "out_start")(n2w 0) ->Ya entry(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->Ydy a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n YG<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
Ycv bs tx msg fence first a sender ->Ycb a bs tx msg fence first ca ->
Ya entry(strlit "cm")m ->Ya entry(strlit "contract_address")ca ->
Ya entry(strlit "child_mark")sp ->Ya entry(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals entry=globals a|+ (strlit "scratch_ptr",ValWord m) ->
Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word ca ->
Yj entry m 152=Yj a ev 168 ->Yj entry m 160=Yj a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->
Yj entry m 40=panSem.Word gas ->Yj entry m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra d result ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached YA d YfE z/\evaluate(YfE,z)=(Some(panSem.Return rv),final) /\
Yl result=Yl final/\Tables z/\Key z ca/\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiP z(strlit "csnap"::YfD) /\
Ya z(strlit "child_mark")sp/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\Yj z m 32=panSem.Word ca/\
Yj z m 16=panSem.Word sender/\Ycv bs tx msg fence first z sender/\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m/\w2n m+176<=w2n rec/\
Yj z m 40=panSem.Word gas/\Yj z m 48=panSem.Word bank/\
YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh z/\Yeb d z ev rec/\Ydy z ev/\
spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size((St&Prior) &Buf)Len Credit
Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(Yn _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(YgiF a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Yb6 a entry bs tx msg fence first).
{ intros owns R.
refine(YiS a entry bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Yb9 a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:YqE r)by(destruct Outcome as[(_&Ret)|(ex& -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(Yifc bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower
D Site Dispatch U P Call Cut Floor(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)
Me Te K Cm Kind To Ptr Rflow Run)
as(z&final&Exit&Loc&Keys&Hi&Tz&Kz&Hold&Words&Guard&Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yj z ev i=Yj entry ev i)by(intros;apply High;rewrite Yq by lia;lia).
pose proof(proj1 St)as(Ev&Cur& (w&Empty) &_).
assert(Active:YF z ev)by(unfold YF;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:Ybh z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:Yeb d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i&Small& ->)|Big] &_);[rewrite Yq by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->Yj z ev i=Yj a ev i).
{ intros i I;rewrite Fields by lia;unfold Yj;apply Outside;right;rewrite Yq by lia;lia. }
assert(Le:Ydy z ev)by exact(YrQ a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,Ybi;rewrite !SameCredit by auto;exact Credit).
destruct(Yghq entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)
as[(ex&Err&Same)|(rv&dep&Ret&Cell&Depth&Open&Body)].
- left;exists ex.
destruct Outcome as[(_&val&V)|(_&_&V)];[rewrite Err in V;discriminate V|].
split;[now rewrite<-V|].
change(Yra d(Yl result)ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _) (N.le_trans _ _ _(N.le_add_r _ _)Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One&_)|(ex&Err&V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(Yn _ _ _ _ _ _ Dispatch(Yn _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap&Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0&H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfD List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfD List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfD List.map List.In];auto 8);exact Ca|].
split;[unfold Yj;rewrite High;[exact To|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact From|rewrite Yq by lia;lia]|].
split.
{ refine(YgK entry z bs tx msg fence first sender Hold _).
exact(YgK a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yj;rewrite High;[exact Gas|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact Bank|rewrite Yq by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QcaO.

Module QcaP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbs9 Qbc9 QJj QZ1 QbbL Qbtb Qbtc QbtZ Qbu5 QbsL Q7r Qbc7 Qbs7 Qaw1 QY Q6n Qff QZ Qap Qbr Q9A QXU QpW QaN QQ Qao QJ QcXT Qaa QN QG Qba Qgn QRd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yife(start s h:S)ev rec:
mapped start ->reached QG.entry_call start(creation_body false)h ->
YH ev ->w2n rec+104<=w2n ev ->
(forall o site args,YN site(strlit "get_account")args ->
Y6w(creation_prefix false)h o ev rec site(strlit "get_account")args) ->
YhDt s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target(fun p=>YLl p||account_mark p) [] (creation_body false)=Some YhCh)
by reflexivity.
destruct(YTR _ _ _ _ _ _ _ To Cut eq_refl)as(y&ToY&Bind).
assert(First:prefix_target(fun p=>account_mark p||YhCm p) [] (creation_body false)=Some(Y7S false))
by reflexivity.
destruct(YTR _ _ _ _ _ _ _ ToY First eq_refl)as(z&ToZ&Rest).
pose proof(YYB _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y0F _ _ _ _ _ _ Rest eq_refl)as(mid&Extend&DecMsg).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(YhA5 start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm&Vm&Paid).
destruct(YUg _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v&ReadMsg&Last).
pose proof(YYB _ _ _ _ _ _ Last(at_mark account_mark YhCh(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Yh9c YLl(YUf false)x y(strlit "a")One(strlit "get_account")[YS4](YUf false)eq_refl Bind)
as(p&ls&rt&val&out&Entry&Run&Final&_).
pose proof(YYB _ _ _ _ _ _ Final(at_mark YLl(YUf false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YhCi _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St&_) &Bf&Ga) &_).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y(before_mark Yjh YhCh) [YS4] (conj eq_refl eq_refl)
y p ls rt _ out(cut_path_reaches _ _ _ _ _ Pick)Ix Entry Run Logic.I)as(LiveOut&Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yj x ev i=Yj mid ev i).
{ intros i Bound;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qba.Ybi;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St&Obs) &Bf&Ga) &Len).
refine(conj(conj(conj _ _)_)(YrQ mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite<-(Obs q W);apply High;destruct W as[[(i&I& ->)|Hi]_];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End QcaP.

Module QcaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbc9 Qbc7 Ql3 Qax Qan QaJ Qcs QbN QcG Qft QfO Qao QJ QaS QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example address_floor_checked:
YjS[]YA=true/\YhI YA=true/\
excludes_site YlQ Yl2 YA=true/\
List.forallb(YaG YLl writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yiff {F}(d x:state 64 F)second:
code d=Yi ->YaJ(w2n YG)(globals d) ->
reached YA d(YUf second)x ->
forall hp,Yo x hp ->w2n YG<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached YA d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Mark:YLl(YUf second)=true)by(destruct second;reflexivity).
destruct(Ym9 YA d _ Code NoReset YLl Table Marks Pure Alloc _ _ Site Mark)
as(h&H&Bound&_).
unfold Yo in Ptr;rewrite Ptr in H;injection H as<-;exact Bound.
Qed.
End QcaQ.

Module QcaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbsD Qbs9 Qbc9 QJj QZ1 Qbu4 Qbtb Qbtc Qbu5 Qbc7 QVs Qaw1 Qah QgA Qb3 Qan Qff QaJ Qap Qcb QXU QaN QQ Qab QJ Qac QcaQ QaS Qaa Qj2 QN QG Qgn QRd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).

Theorem Yifg(start s d h u next pre:S)second ev rec:
mapped start ->reached QG.entry_call start(creation_body second)h ->
Scratch h ->code d=Yi ->YaJ(w2n YG)(globals d) ->
reached YA d(creation_body second)h ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
caller_path Yjh(YCs second)u(creation_body second)h ->
caller_path YhCm(Y7S second)next(creation_body second)h ->
YlT s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->

YhDt s h second ev rec ->
Yeb s pre ev rec/\Ydy pre ev/\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>Yjh p||YLl p) [] (creation_body second)=Some(YUf second))
by(destruct second;reflexivity).
destruct(YTR _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x&To&Rest).
assert(Cut2:prefix_target(fun p=>YLl p||YhCm p) [] (creation_body second)=Some(Y7S second))
by(destruct second;reflexivity).
destruct(YTR _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y&To2&More).
pose proof(YYB _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YSE(creation_body second)=true/\
keeps_key(strlit "keccak_pad")YSE(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yak _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yak _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold Yb4;rewrite A,B;exact ScratchH. }

pose proof(Yiff d x second Code Alloc(Yn _ _ _ _ _ _ Inside Site))as Low.
destruct(YhDs s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)
as((((_&Obs) &_) &Al) &Cost).
destruct(YAx _ _ _ _ _ Path)as(z&Normal&End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
change(Yeb s(Yl pre)ev rec/\Ydy(Yl pre)ev/\
spendable(Yl pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End QcaR.

Module QcaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbsD QJj QZ1 Qbtc Qbtz QBd Qbu5 QbtK QVs QT QbEW QcLu Qke QcM3 Qau QgA Qb3 Qan Qff QaJ Qap QaF Qaj QbEJ Qcb QXU QaN QQ Qab Qai QJ Qac QcaP QcaR QcXT QaS Qaa QN QG Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yifh(s h t:S)second ev rec r:=
forall pre u ls rt mid,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path Yjh(YCs second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)YbB ls rt ->
reached(creation_body second)h YbB en ->Y0L u en mid t r ->
Yeb s pre ev rec ->Ydy pre ev ->spendable pre ev+2<=spendable s ev ->
YVq s t ev rec r.

Theorem Yifi input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,d)=(None,result) ->lower<=clock result ->
YaJ(w2n YG)(globals d) ->
Yay s ev rec ->YqE r ->
YH ev ->w2n rec+104<=w2n ev ->YlT s ev rec s ->
(second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->
Yifh s h t second ev rec r ->
evaluate(creation_body second,h)=(r,t) ->YVq s t ev rec r.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Dispatch Via))as M.
destruct(YQb h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target Yjh[] (creation_body second)=Some(YCs second))
by(destruct second;[exact create2_cut|exact YfZh]).
destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YAx _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-E;exact M).
exact(YhDe s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(YAx _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YF h ev)by(change(YF(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhDf s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start _ YA M0 Base ltac:(vm_compute;reflexivity)
Dispatch)as Scratch.
assert(ScratchH:Yb4 h Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(Yn _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhDt s h second ev rec).
{ destruct second;[exact(YhDu start s h ev rec M0 AtH Fr Gap)|].
refine(Yife start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiYd input ctxt s0 k lower d result h o ev rec Yjh(Yh guestFn_op_create)
node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi5g start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret
(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(Yifg start s d h u next pre second ev rec M0 AtH ScratchH
(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(Tail pre u ls rt mid Exec Eq Path Entry At Out Seen Len Budget).
Qed.
End QcaS.

Module QcaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QbRQ Qk0 Qjj BBCopy QJj Qhh QBd Qbr9 Qbr8 Qef QbtK Qdg QT QU Qke Q6A Qb3 Qly Qan Qff QaJ Qc4 QaX Qbe Qap Qb4 Qak Qf5 QbM Qaj QaM QcO QwN QbEK Quo QpW QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qac Qag QcaS QcOf QcOF QaS QN QAu QG Qat QtX QcMx Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yifj(a:S)op ev rec:=
forall d e t r,op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->Yl e=Yl a ->
evaluate(Yff d,e)=(r,t) ->YqE r ->
forall bs tx msg fence first,
(forall pre,evaluate(creation_prefix d,e)=(None,pre) ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152) ->
Yifh a e t d ev rec r.

Lemma Yifk input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start(lower+1) ->YAv start(lower+1) ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->(lower+1)<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->
Ydy a ev ->Yifj a(w2n op)ev rec ->Yl5 a u ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi92 a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaJ(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcB bs tx msg fence first a ev)by exact(YfT bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Outcome:forall e t r,reached YA a(Yh(Yaz(w2n op)))e ->
Yl e=Yl a ->evaluate(Yh(Yaz(w2n op)),e)=(r,t) ->
YqE r ->YVq a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yaz(w2n op))=Yff d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiDn input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(Yifi input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder
D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)
_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(Yh7a(w2n op)YA a a u ev rec Kind(reached_root _ _)
Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End QcaT.

Module QcaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbbP Qef Qb6 QY QT QU Qke Q6A QcMW Qd9 QgA Qqx Qb3 QaJ QZ Quo QbT QA1 QZs QVg Q5v Qai QJ Qaa QN QkE QG Qba Qgn Qa6 Qsu Qkb QbM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Theorem Yifl input ctxt s0 k lower(a u h x:S)ev rec bs tx msg fence first ls z val addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YJm a h ev bs tx msg fence first ->Yay h ev rec ->w2n rec+104<=w2n ev ->
Yad h ev ->YIk h x ev ->
let g:=set_locals ls(dec_clock x)in
reached YbB h(Yh guestFn_get_account)g ->
Ya g(strlit "addr")addr ->Ycv bs tx msg fence first h addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
qbb h ev rec post/\Yeb h post ev rec/\Yj post ev 32=Yj h ev 32/\
spendable post ev=spendable h ev.
Proof.
intros Decl start U P Site Rd DRun Cut
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&Journal)
Stack Gap Buf Clear g Child Addr Key0 Body post.
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof(Yfo x g _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ig.
assert(Kg:Ycv bs tx msg fence first g addr).
{ refine(Ylm bs tx msg fence first x g addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x g bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
assert(Phase:YGd true g tx addr).
{ destruct(Ywd bs tx msg fence first g addr Kg(proj2(proj2 Ig)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ g bs tx addr(proj2(proj2 Ig))(Yi5V g bs pl rows n bo arr tx log builder msg fence first addr Ig Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ig)))High).
- right;exact Res. }

destruct(YeV h ev rec Stack)as(cur&Cur&Lower&Upper).
assert(Sg:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord cur)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord cur));now rewrite(proj1 Clear). }
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros q I.
exact(YIF input ctxt s0 k g z val q cur lower bs pl rows n bo arr tx log builder msg fence first
Decl(Yn _ _ _ _ _ _ Site Hit) (proj1 Ig)addr Phase Addr Sg ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory h q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Clear))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
{ assert(Bx:qbb h ev rec x).
{ refine(YfzK h x h ev rec Fr Gap(proj1 Clear)_(conj(conj Stack(fun _ _=>eq_refl))Buf)).
intros q Q;apply(proj2(proj2(proj2 Clear)));intros i I Same;subst q.
destruct Q as[Lo|[Hi|(j&J&Eq)]].
- cbn in I;rewrite Yq in Lo by lia;lia.
- cbn in I;rewrite Yq in Hi by lia;lia.
- apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I,J;lia. }
exact(Ypa h z post ev rec eq_refl
(Yi3f input ctxt s0 k g z h ev rec val cur lower bs pl rows n bo arr tx log builder msg fence first
Decl(Yn _ _ _ _ _ _ Site Hit)U P Body ltac:(lia)Fr Gap(proj1 Ig)addr Phase Addr Sg Lower Upper
(Ypa h x g ev rec eq_refl Bx))). }
split.
- intros q(See&_);apply Watch.
+destruct See as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia.
+intros i I;apply YTL;[exact(Y9V ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj h ev i).
{ intros i I;apply Watch;[rewrite Yq by lia;lia|].
intros j J Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybi;rewrite !W by auto;reflexivity].
Qed.
End QcaU.

Module QcaV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QYG QbbM QbbP QbbL Qhh Qbtl QBd Qbtv Qbr9 Qbr8 QbfV Qef QbtK QY QT QU Qke Q6A QgA Qb3 Qly Qff QaJ Qaj QaN QQ Qab Qai QJ Qac QcaT QcaU Qaa QN QG Qgn Qbtu QbbQ QbM Qkb Qsu QcNA QcLg.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yifm(a:S)ev rec:=
forall w last o,
reached YA a YgH w ->mapped w ->
Yi4p w ev ->Yi9h a w ev ->
qbb a ev rec w ->Ydy w ev ->spendable w ev+2<=spendable a ev ->
YqE o ->evaluate(YgH,w)=(o,last) ->
YO6 w last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec).

Lemma Yifn input ctxt s0 k lower(a result:S)op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,result) ->lower<=clock result ->
w2n rec+104<=w2n ev ->Yifm a ev rec ->Yifj a op ev rec.
Proof.
intros D start U P Site DRun Low Gap Callback second h t r Kind Via E Run0 Fl bs tx msg fence first Prefix Sender
pre u ls rt mid en Exec Eq Origin Entry At Out Prior Len Budget.
destruct(Sender en At)as(Named&ca&LocalKey&KeyCa&Link).
pose proof Named as(pl&rows&n&bo&arr&log&builder&sp&Fr&A&Empty&Idx&Target&_).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
pose proof(proj1(proj1(proj1(Prefix pre Exec))))as Stack.
pose proof(proj1 Stack)as(Ev&Cur&Emp&_).
assert(StackEn:Yay en ev rec)by(change(Yay(Yl en)ev rec);rewrite<-Eq;exact Stack).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Via At)as Rd.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
enough(exists o,evaluate(YbB,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o&Body&Flow&Throw).
{ destruct(YgZf en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R:r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e& -> &Err&_)|(v&w&Ok&_)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(Yra a(Yl t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- destruct(YgkJ en mid ev msg bs tx fence first o Me Fr A Empty Target ltac:(lia)Flow Run)
as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&Arg& (Key&_) &Read&Post&Tail&Exit).
assert(Buf:Yad en ev).
{ change(Yad(Yl en)ev);rewrite<-Eq;exact(proj1(proj2(proj1(Prefix pre Exec)))). }
destruct(Yifl input ctxt s0 k lower a result en x ev rec bs tx msg fence first ls' z val addr
D U P Site Rd DRun Low Named StackEn Gap Buf Clear Visit Arg Key Read)as(Banks&Obs&Size&Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in*.
assert(Seen:Yeb a post ev rec).
{ intros q I;rewrite(Obs q I),<-(f_equal memory Eq:memory pre=memory en);exact(Prior q I). }
assert(AlignPost:Ydy post ev).
{ refine(YrQ pre post ev Len(eq_trans Size _));unfold Yj;now rewrite(f_equal memory Eq:memory pre=memory en). }
assert(Credit:spendable post ev+2<=spendable a ev).
{ rewrite Debit;change(spendable(Yl en)ev+2<=spendable a ev);rewrite<-Eq;exact Budget. }
assert(Result:YO6 post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec)).
{ destruct(YhDQ post last ev rec o(path_mapped _ _ _ _ Me Post)Fr Gap
(proj1(proj1 Banks))Flow Tail)as[Reject|Warm];[now left|].
destruct Warm as(w&fin&VisitW&Fw&_&RunW&Fend).
pose proof(Yn _ _ _ _ _ _ Post VisitW)as PathW.
destruct(Yi9m input ctxt s0 k lower a result en w ev bs tx msg fence first
D U P Site Rd DRun Low Me Named PathW)as(Row&Index).
assert(Q:qbb a ev rec post)by exact(conj(conj(proj1(proj1 Banks))Seen)(proj2 Banks)).
assert(Lw:Ydy w ev)by(change(Ydy(Yl w)ev);rewrite Fw;exact AlignPost).
assert(Cw:spendable w ev+2<=spendable a ev)by(change(spendable(Yl w)ev+2<=spendable a ev);rewrite Fw;exact Credit).
pose proof(Callback w fin o(Yn _ _ _ _ _ _ Rd PathW) (path_mapped _ _ _ _ Me PathW)
Row(Index ca LocalKey KeyCa Link) (YgV a post w ev rec Fw Q)Lw Cw Flow RunW)as Paid.
change(YO6(Yl w) (Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a(Yl fin)ev rec))in Paid.
rewrite Fw,<-Fend in Paid;exact Paid. }
destruct Out as[(ex& -> &Err&Back)|(v&w&Return&Started&Back)].
+rewrite Body in Err;injection Err as ->.
change(YVq a(Yl t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0&_&Fault)|(Bad&_)]];[|exact Fault|discriminate Bad].
exact(YhDS a post last ev rec _ Flow Seen AlignPost ltac:(clear -Credit;lia)Reject).
+rewrite Body in Return;injection Return as ->.
change(YVq a(Yl t)ev rec r);rewrite Back.
refine(YhDT a post last u mid w ev rec v r(YQ _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(clear -Credit;lia)Exit Started _).
destruct Result as[Reject|[(ex&Bad&_)|(Ok&Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right. }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcaV.

Module QcaW.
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
Import QcLJ Qbg QT QU Qap QFs Qaj QbNG Qkb Qsu QQ QbT Qbm Qab QVg Qai QJ Qaa QXy QaI QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yifo input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YGd true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YQ2 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3r x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3e input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5r en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|exact High].
exact(Ypa o last _ ev rec eq_refl(YBZ o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
End QcaW.

Module QcaX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QYQ QUv Qbtl QBd Qbr9 Qbr8 QY QcNA QcN6 QcLf QcLg Qff QaJ QZ QbNG QCd Qkb Qsu Qsz QQ Qe8 Qbn QJ Qac QcaV QzR QN QkE Qas Qba Qgn Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yifp(a w t:S)ev rec:
mapped w ->w2n rec+104<=w2n ev ->Yi4p w ev ->Yi9h a w ev ->
qbb a ev rec w ->evaluate(QUv.YtF,w)=(None,t) ->
Yi9T a t/\qbb a ev rec t/\Yj t ev 32=Yj w ev 32/\spendable t ev=spendable w ev.
Proof.
intros M Gap(hp&row&Cell&Ready&Hp&Lim)Index Q Warm.
split;[exact(Yi9i a w t ev M Index Warm)|].
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&_&_&K&_).
destruct(Yi4n w t ev(Yx row)ca M K Ev
(conj(Ycf w ev 168 M Fr ltac:(lia)eq_refl)Cell)Warm)
as(en&fin&rv&Entry&Exit&_&Tab&Key&Value&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hpe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
pose proof(YK2 en fin hp row ca(n2w 1)rv(YCO w en hp row Entry Ready)
Hpe Lim Me Tab Key Value Body)as High.
destruct(YeV w ev rec(proj1(proj1 Q)))as(sp&_&Low&HighSp).
assert(HL:w2n Yz<=w2n rec)by(change(w2n Yz)with scratchStart;lia).
split.
- pose proof(YgV a w en ev rec Entry Q)as(B&P).
exact(YgV a fin t ev rec Exit(YBZ a en fin ev rec Fr Gap
(YV4 en fin _(proj1 Me)Body)(fun q I=>High q ltac:(lia))B P)).
- assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj w ev i).
{ intros i I;unfold Yj;rewrite(f_equal memory Exit:memory t=memory fin),<-(f_equal memory Entry:memory en=memory w).
apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|unfold spendable,Ybi;rewrite !Keep by auto;reflexivity].
Qed.

Definition Yifq(a:S)ev rec:=
forall t last o,
reached YA a Yga3 t ->mapped t ->Yi9T a t ->
qbb a ev rec t ->Ydy t ev ->spendable t ev+2<=spendable a ev ->
YqE o ->evaluate(Yga3,t)=(o,last) ->
YO6 t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec).

Lemma Yifr(a:S)ev rec:
w2n rec+104<=w2n ev ->Yifq a ev rec ->Yifm a ev rec.
Proof.
intros Gap Next u last o At Mu Row Index Q Len Credit Flow Run.
rewrite Yga4 in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w&Warm&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold QUv.YtF in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(Yjw(QUv.YtF,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yifp a u w ev rec Mu Gap Row Index Q Warm)as(Deploy&Banks&Size&Debit).
rewrite Yga4 in At.
destruct(Next w last o(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm))
(YQ _ _ _ _ Warm Mu)Deploy Banks(YrQ u w ev Len Size)
ltac:(rewrite Debit;exact Credit)Flow Tail)as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcaX.

Module QcaY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbJ QbbT QUv Qhh Qbtl QBd Qbr9 Qbr8 QY QT QcN7 QcN6 Qff QaJ QZ Qap Qkb Qsu Quo QQ QbT QVg Qai QJ Qac QcaW QcaX Qaa QN QkE QG Qba Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yifs(a:S)ev rec:=
forall t last o,
reached YA a YSD t ->mapped t ->Yi9T a t ->
qbb a ev rec t ->Ydy t ev ->spendable t ev+2<=spendable a ev ->
YqE o ->evaluate(YSD,t)=(o,last) ->
YO6 t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec).

Lemma Yift input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->Yifs a ev rec ->Yifq a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last o At M Index Q Len Credit Flow Run.
rewrite Yga8 in At,Run.
destruct(Yghh t last(strlit "alive")One(strlit "is_account_alive")QUv.YnO
YSD o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)
as(b&ls&rt&z&val&fin&Entry&Body&Shape&Ty&Tail&Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yi9X input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia))as Post.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&
Floor&Ix&Created&K&Order&Fc&Ev&Sp&Lo&Rest).
destruct Entry as(vs&Args&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock t))in*.
set(post:=set_var(strlit "alive")val(set_locals(locals t)z))in*.
destruct(YeV t ev rec(proj1(proj1 Q)))as(cur&Cur&_&Upper).
rewrite Sp in Cur;injection Cur as<-.
pose proof(proj1(Yk3 t bs tx msg fence first ca Created(proj2(proj2 Ix))))as Res.
destruct(Yifo input ctxt s0 k en z a ev rec val sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Body ltac:(lia)Fr Gap(proj1(Yfo t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))
ca(readable_frame true t en tx ca eq_refl(or_intror Res))Addr Sp Lo Upper(Ypa a t en ev rec eq_refl Q))as(Bz&High).
pose proof(Ypa a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybi;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin o Path(YQ _ _ _ _ Body M)Post Banks
(YrQ t post ev Len(Keep 32 ltac:(auto)))ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YO6 post(Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a(Yl fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcaY.

Module QcaZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QYQ QUv Qbtl QBd Qbr9 Qbr8 QY QcNA QcN6 QcLf QcLg Qff QaJ QZ QbNG QCd Qkb Qsu Qsz QQ Qe8 Qbn QJ Qac QcaV QzR QN QkE Qas Qba Qgn Qad Qae QcaW QcaX QcN7 QbbT QbJ Qhh QVg Quo QbT QG Qai Qaa QT Qap Qam Qbm QU QcaY Qbtf QME Qab QN7 Q0y QpW Qd8 Qa6 QgA.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma Yifu(a t w:S)ev rec:
YH ev ->w2n rec+104<=w2n ev ->gas_step t w ev ->qbb a ev rec t ->
qbb a ev rec w/\Yj w ev 32=Yj t ev 32.
Proof.
intros Fr Gap(G&_&_&W) (B&P).
assert(K:forall i,i<=40 ->Yj w ev i=Yj t ev i).
{ intros i Bound;apply W;intros j J Eq;apply Ydn in Eq;
change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
refine(conj(conj(Yfyl t w a ev rec Fr Gap G _ B)
(YiL t w ev _ _ P))(K 32 ltac:(lia))).
- intros q Away;apply W;intros i I;apply Away;cbn[Yjv List.In]in*;tauto.
- now rewrite G.
- intros i I;apply K;destruct I as[->|[->| ->]];lia.
Qed.

Definition Yifv(a:S)ev rec:=
forall w last gas o,
reached YA a YFW w ->mapped w ->Yi9T a w ->
qbb a ev rec w ->Ydy w ev ->Ya w(strlit "create_gas")gas ->
spendable w ev+w2n gas+2<=spendable a ev ->
YqE o ->evaluate(YFW,w)=(o,last) ->
YO6 w last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec).

Lemma Yifw(a:S)ev rec:
YH ev ->w2n rec+104<=w2n ev ->Yifv a ev rec ->Yifs a ev rec.
Proof.
intros Fr Gap Next t last o At M Index Q Len Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
destruct(YhD4 t last ev o M Fr Act Flow Run)as[(Step&Loss)|(w&fin&gas&Visit&Step&Names&Arg&Bound&Tail&Exit)].
- destruct(Yifu a t last ev rec Fr Gap Step Q)as(((Stack&Obs) &_) &Size).
left;refine(conj(conj Stack _)(conj Size Loss)).
intros q I;rewrite(Obs q I);symmetry;exact(proj2(proj1 Q)q I).
- destruct(Yifu a t w ev rec Fr Gap Step Q)as(Banks&Size).
pose proof(Next w fin gas o(Yn _ _ _ _ _ _ At Visit)(path_mapped _ _ _ _ M Visit)
(Yi9V a t w ev Index Act Step Names)Banks(YrQ t w ev Len Size)Arg ltac:(lia)Flow Tail)as Paid.
change(YO6 w(Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a(Yl fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
+intros q I;rewrite(Obs q I:memory last q=memory w q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
+change(spendable last ev<=spendable w ev)in Loss;lia.
Qed.
End QcaZ.

Module Qcaa.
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
Import Qbbp Qbby Qbc4 Qb9E Qb9J QT QU QcLc QcLb QcLZ Qap Qaj Qkb Qsu QQ QbT Qab QVg Qai Qaf QJ Qgr Qac Qfd Qnx Qaa QaI QN QkE Qnw QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem Yifx input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ intros addr _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YgV o s x ev rec Ex I)as Ix.
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
intros addr Hi.
rewrite(f_equal memory Et:memory t=memory b),<-(f_equal memory Ex:memory x=memory s).
transitivity(memory a addr).
- refine(YgbD input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia.
- rewrite(f_equal memory Ea:memory a=memory y).
apply(Yf5U x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia.
Qed.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem Yify input ctxt s0 k(en z o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycl en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YnC en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4d input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(YnC en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeV en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3f input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YgV o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
intros addr Hi;rewrite(f_equal memory Frame:memory z=memory last).
transitivity(memory x addr).
2:{ exact(YIF input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yifx input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key
(Ycl mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YgV o mid x ev rec eq_refl Im)addr Hi).
Qed.
End Qcaa.

Module Qcab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbJ QUv Qhh Qbtl Qya QBd QN7 Qbr9 Qbr8 Qb6 QeE QY QT QU Qke QcLc QcN6 QQG QcNF Qff QaJ QZ Qap Qkb Qsu Quo QQ QbT Qai QJ Qac QcaZ Qcaa Qaa QN QG Qba Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yifz(a:S)ev rec:=
forall t last gas o,
reached YA a gc_t2 t ->mapped t ->(exists child,Yi9D t child) ->
qbb a ev rec t ->Ydy t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->
YqE o ->evaluate(gc_t2,t)=(o,last) ->
YO6 t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec).

Lemma Yig0 input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->Yifz a ev rec ->Yifv a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M Index Q Len Arg Credit Flow Run.
unfold YFW in At,Run.
destruct(Yghh t last(strlit "deployable")One(strlit "account_deployable")QUv.YnO
gc_t2 o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)
as(b&ls&rt&z&val&fin&Entry&Body&Shape&Ty&Tail&Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
pose proof(Yi9u input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia)
(dispatch_journal input ctxt s0 k a _ _ _ D Site Path(proj1 journal_globals_fixed)))as Post.
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&
Floor&Ix&Created&K&Order&Fc&Ev&Sp&Lo&Rest).
destruct Entry as(vs&Args&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock t))in*.
set(post:=set_var(strlit "deployable")val(set_locals(locals t)z))in*.
assert(Seed:deploy_seed en).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
pose proof(Yfo t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
assert(Ce:Ycb en bs tx msg fence first ca)by exact(Yb9 t en bs tx msg fence first ca
(Ya1 t en _ _ _ _ _ eq_refl)Created).
destruct(Yk3 en bs tx msg fence first ca Ce(proj2(proj2 Ie)))as(Tk&Bk).
exact(conj Floor(conj(proj1 Ie)(conj Tk(conj Bk Addr)))). }
pose proof(Ypa a t en ev rec eq_refl Q)as Qe.
pose proof(Yi4e input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as Bz.
pose proof(Yify input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as High.
assert(ArgPost:Ya post(strlit "create_gas")gas).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg. }
pose proof(Ypa a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybi;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin gas o Path(YQ _ _ _ _ Body M)Post Banks
(YrQ t post ev Len(Keep 32 ltac:(auto)))ArgPost ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YO6 post(Yl fin)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a(Yl fin)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a(Yl fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qcab.

Module Qcac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbeP Qhh Qbti Qbtl Qya QBd Qbtj QB2 Qbr9 Qbr8 QBY Qef Qb6 QeE QY QU QQG QL3 QIG QEF QQA Qff QaJ QZ Qap QaF QbNG Qkb Qsu QQ QbT Qab Qai QJ Qac Qcab QcaZ Qaa QN QkE QG Qba Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yig1(a:S)ev rec:=
forall t last gas o,
reached YA a(nonce_tail false)t ->mapped t ->Yi9D t ev ->
qbb a ev rec t ->Ydy t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->
YqE o ->evaluate((nonce_tail false),t)=(o,last) ->
YO6 t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a last ev rec).

Lemma Yig2 input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->Yig1 a ev rec ->Yifz a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M(child&Index)Q Len Arg Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
assert(EvEq:child=ev).
{ destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&_&A&_).
unfold YF in A,Act;rewrite Act in A;now injection A. }
subst child.
destruct(YhD8 t last ev o M Act Flow Run)as(hit&x&stop&To&Step&Names&Gas&Debit&Arm&Exit).
destruct(Yifu a t x ev rec Fr Gap Step Q)as(Qx&Lx).
destruct(Yi9E t x ev Index Step Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&
_&Ax&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M To)as Mx.
destruct(YghU x stop hit sender o Mx Addr Flow Arm)as(en&fin&rv&after&SiteN&Init&KeyN&Nonce&Out&Loc&Path&Tail).
pose proof(Yn _ _ _ _ _ _ At To)as Rd.
pose proof(Yn _ _ _ _ _ _ Rd SiteN)as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ynz x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx SiteN)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
pose proof(YgV a x en ev rec Init Qx)as Qe.
destruct(YeV en ev rec(proj1(proj1 Qe)))as(sp&Sp&Lower&Upper).
destruct(Yi3k input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Me Te KeyN Read Je Sp Floor Nonce ltac:(lia))as(_&High).
pose proof(YgV a fin after ev rec Out
(YBZ a en fin ev rec Fr Gap(Yi3y en fin sp rv Me Sp Nonce)
(fun q H=>High q ltac:(lia)ltac:(lia))(proj1 Qe)(proj2 Qe)))as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj after ev i=Yj x ev i).
{ intros i I;unfold Yj;rewrite(f_equal memory Out:memory after=memory fin),<-(f_equal memory Init:memory en=memory x).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Size:Yj after ev 32=Yj t ev 32)by exact(eq_trans(Keep 32 ltac:(auto))Lx).
assert(Budget:spendable after ev=spendable t ev).
{ rewrite<-Debit;unfold spendable,Ybi;rewrite !Keep by auto;reflexivity. }
pose proof(path_mapped _ _ _ _ Mx Path)as Ma.
pose proof(Yn _ _ _ _ _ _ Rd Path)as After.
enough(YO6 after stop ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a stop ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a stop ev rec))as Paid.
{ change(YO6 after(Yl stop)ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra a(Yl stop)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 a(Yl stop)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I:memory last q=memory after q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Budget in Loss. }
destruct hit.
- left;pose proof(proj1(proj1 Banks))as St.
exact(conj(proj1(Ygha after stop ev rec o Ma Fr Gap St Flow Tail))
(YhD7 after stop ev rec o Ma Fr Gap St Flow Tail)).
- refine(Next after stop gas o After Ma _ Banks(YrQ t after ev Len Size)_ ltac:(rewrite Budget;exact Credit)Flow Tail).
2:{ unfold Ya;rewrite Loc,Gas;exact Arg. }
destruct(Yi9I input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Me Te KeyN Read Je Floor Nonce ltac:(lia))as(Tf&Pres).
destruct(Ynz fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb9 en fin _ _ _ _ _ _ Pres Ke))as(Ta&Ka).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj(proj1(proj1(proj1(proj1 Banks))))(conj Ta(conj _(conj _(conj _(conj Floor(conj _ Ka)))))))).
+unfold Ya;rewrite Loc;exact Addr.
+exact(YgK en after bs tx msg fence first sender
(YeL en fin after _ _ _ _ _ Pres(Ya1 fin after _ _ _ _ _ Out))Read).
+rewrite(dispatch_journal input ctxt s0 k a _ after _ D Site After(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k a _ en _ D Site Visit(proj1 journal_globals_fixed));exact Je.
+unfold Ya;rewrite Loc;exact Ca.
Qed.
End Qcac.

Module Qcad.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qbeg Qbtn Qbr9 Qbr8 QBY Qef QY Qgu QT QU Qan Qff QaJ Qkb Qab QJ Qac Qcac Qaa QN QkE QdF Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yig3(d:S)ev rec:=
forall(a site final:S)m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first,
reached YA d(nonce_tail false)a ->
reached(nonce_tail false)a(Yh guestFn_start_child)site ->
evaluate(Yh guestFn_start_child,site)=(r,final) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
Ya site(strlit "kind")(n2w 2) ->YiP site YfD ->
Ya site(strlit "out_start")(n2w 0) ->Ya site(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->Ydy a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n YG<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
Ycv bs tx msg fence first a sender ->Ycb a bs tx msg fence first ca ->
Ya site(strlit "cm")m ->Ya site(strlit "contract_address")ca ->
Ya site(strlit "child_mark")sp ->Ya site(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals site=globals a|+ (strlit "scratch_ptr",ValWord m) ->
Yj site m 16=panSem.Word sender ->Yj site m 32=panSem.Word ca ->
Yj site m 152=Yj a ev 168 ->Yj site m 160=Yj a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) ->
Yj site m 40=panSem.Word gas ->Yj site m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra d final ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 d final ev rec).

Lemma Yig4(d:S)ev rec:
w2n rec+104<=w2n ev ->Yig3 d ev rec ->Yig1 d ev rec.
Proof.
intros Gap Next a stop gas o Path Ma
(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&
Fr&Act&T&Sender&Key&J&Floor&Ca&New)Q Len Arg Budget Flow Run.
pose proof(proj1(proj1 Q))as Stack.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(YeV a ev rec Stack)as(ptr&Ptr&_&Cap).
rewrite Sp in Ptr;injection Ptr as<-.
destruct(YhDH a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)
as(x&z&At&Eq&Cx&Sx&Mark&Mem&Gx&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YhDJ x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Gx Flow Body)as(m&caller&mid&bank&Visit&Cm&Cs&Ms&Fs&_&Fits&Room&Gl&From&To&A&B&Outside&Gas&Bank&Tail&Exit).
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Mx Visit)as Mc.
destruct(YgiD caller mid m sp fp ca o(proj1 Mc)Cm Ms Fs Cs Flow Tail)
as(site&final&r&Site&Frame&Msg&Kind&MarkSite&MemMark&Start&Size&Contract&Scalar&Child&End2&Result).
assert(Back:Yl stop=Yl final)by exact(eq_trans End(eq_trans Exit End2)).
right;change((exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yra d(Yl stop)ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yl5 d(Yl stop)ev rec)).
rewrite Back.
refine(Next a site final m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first Path
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Site))Child Result Kind Scalar Start Size
Q Len Budget Floor J T Key New Msg Contract MarkSite MemMark Low Fits Room Cap _ _ _ _ _ _ _ _).
all:try(rewrite(f_equal globals Frame:globals site=globals caller);exact Gl).
all:unfold Yj;rewrite(f_equal memory Frame:memory site=memory caller);assumption.
Qed.
End Qcad.

Module Qcae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYG Qbtq Qya QOM QBd Qbtk Qbew Qbtr QON Qbev QB2 Qbr9 Qbr8 Qbts Qbsq Qbff QbfM Qef Qx2 QeE Qar QY QgA Qan Qff QaJ QZ QbF Qap Qbh Qaj QaC QbI QQ Qa8 Qab Qai QJ QaV Qac Qag Qaa QN QG Qgn Qbi Qav QcaO Qcad Qb6 Qhh QBY Qkb QdF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Theorem Yig5 input ctxt s0 k d u lower ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->
Yig3 d ev rec.
Proof.
intros D start Site U P CallD CutClock Fr Gap a e last m0 sp0 fp sender0 ca bank0 gas o r bs pl rows n bo arr tx log builder msg fence first
Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0.
assert(Time:lower<=clock(snd(evaluate(YA,d))))by(now rewrite CallD).
destruct(Yifd bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u lower ev rec
a e last m0 sp0 fp sender0 ca bank0 gas o r D Site U P CallD CutClock Fr Gap Route Next Run Outcome Kind0 Scalars Start0 OutSize
Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0)
as[Fault|
(z&done&m&bank&rv&sender&sp&Ret&Reach&Eval&Back&Tbl&K&Cm&Kind&Sc&Sp&Room&Cap&
Off&Size&Ca&Target&From&Sender&Ptr&Low&Below&Gas&Bank&Ez&Cz&Empty&Obs&Length&Budget)].
{ now left. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(Ygii YA d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXb input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc&Bottom&Sep&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower.
pose proof(Yel z op bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Tbl)as Tp.
pose proof(Yb9 z op bs tx msg fence first ca(Ya1 z op _ _ _ _ _ E)K)as Kp.
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.

destruct(YhDN op opened entry m ca ev rec child cr gas bank Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other
ltac:(unfold Yj;rewrite Me;exact Gas)ltac:(unfold Yj;rewrite Me;exact Bank))as(Zero&Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite<-(dispatch_journal input ctxt s0 k d _ a _ D Site Route(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ refine(YgK z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya1 z op bs tx msg fence first E owns Rt)). }
assert(Start:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(YhB3 input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YhDO d z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)
Record Zero Upper(eq_trans(f_equal(@Yy _)Back)End)_ Length _ Paid).
- exact Obs.
- rewrite Total;exact Budget.
Qed.
End Qcae.

Module QrU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY BBPc QbRl Qbr7 Qbr8 QbRt QfY QT Qff QaJ Qc4 QaX Qb4 Qak QaF QcO QQ QaL QbP Qcm Qbm Qab Qai QaE Qcu QJ Qac QqX QuH Qjf Q1q Qe4 QdD Qj1 QcaM Qaa QUl QaR QN Qi5 QG Qat.
Import Qcae Qcad Qcac Qcab QcaZ QcaX QcaY QcaV QcaT Qb3 Qap QbM Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yig6(start head:S)lower(Inv Active:S->Prop):=
Yif1 start head lower Inv Active YbS.

Theorem Yig7 input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->Yb1 start lower ->
(forall x,Inv x ->exists owns,Y7 x bs tx msg fence first owns/\Yi4 head msg owns) ->
let Active:=Yhf start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yig6 start head lower Inv Active ->
Yif1 start head lower Inv Active YifM.
Proof.
intros D start main M Sys Path U P TimeSys Seeds Owners Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other Done)|].
assert(Code:w2n b=241 \/w2n b=242 \/w2n b=240 \/w2n b=245)by(cbn[List.In]in In;intuition congruence).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Root Loop)as At.
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Inside:reached driver head YV(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg6b _ head(dec_clock x)y C Inside Run)
as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
assert(NoPrice:~YeJ a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi0d b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
destruct Code as[->|[->|[->| ->]]];reflexivity. }
assert(Writer:List.In(w2n b)Yfw)by(destruct Code as[->|[->|[->| ->]]];cbn[Yfw List.In];auto 24).
pose proof(YBg(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first Inv Root Owners)as(GS&Creates&AWH&_).
pose proof(Yn _ _ _ _ _ _ Root Loc)as Site.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Ydy x ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
assert(Result:Yl5 x y ev rec).
{ change(Yl5 a(Yl y)ev rec);rewrite EndClock.
destruct(classical_dec(w2n b=241 \/w2n b=242))as[Paid|Unpaid].
2:{ assert(Cr:w2n b=240 \/w2n b=245)by tauto.
assert(Low:lower<clock result)by(rewrite EndClock in Time;exact Time).
exact(Yifk input ctxt s0 k lower D U P AWH Creates head x y j Root Prefix On Run Next
ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Cr
ev rec Live Buf Fr Gap Arena Aligned
(Yifn input ctxt s0 k lower a result(w2n b)ev rec D U P Site RunCall ltac:(lia)Gap
(Yifr a ev rec Gap
(Yift input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap
(Yifw a ev rec Fr Gap
(Yig0 input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap
(Yig2 input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap
(Yig4 a ev rec Gap(Yig5 input ctxt s0 k a result lower ev rec D Site U P RunCall(N.lt_le_incl _ _ Low)Fr Gap))))))))). }
exact(Yifb input ctxt s0 k sys lower D U P AWH Light GS head x y j Root Prefix On Run Next
ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Paid
ev rec Live Buf Fr Gap Arena(Yn _ _ _ _ _ _ Path Loc)Sys TimeSys Aligned). }
destruct(YHZ(dec_clock x)y j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&childmsg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
- split.
+exact(YgDF x y base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+intros _ _ _ _ _;exact(YgDq x y ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(launch_credit x y ev rec tail root stack base credit child fresh kind childmsg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align&Debit).
split;[exact Align|intros _ _ _ _ _;exact Debit].
Qed.
End QrU.

Module Qr9.
Import QlB QcP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL Qai QJ QN QG Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yig8(x y:S):=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
Yeb x y parent prev/\Yj y parent 32=Yj x parent 32.

Lemma Yig9 input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->
YbR start x ->YbS(dec_clock x)y j ->
Yig8 x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
intros c r p b tail(A&B&Ch0).
pose proof(proj1 Ex)as(Ev&Cur&_);unfold YF in Ev.
rewrite Ev in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(Yls x _ _ _ Ch _ Ch0)as Eq;injection Eq as<- <- <-.
refine(conj R5(conj R6(conj Obs _))).
apply W;right;exists 32;split;[cbn;tauto|reflexivity].
Qed.
End Qr9.

Module Qvm.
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

Import Qgd Qnp Qr9 QbrH QbrI Qap Qae QZ QaF QbY Qcg QbXH Qga Qqp QUF Qdg QY QhB Qd1 QdC Qcx Qh0 Qc4 QaX Qbe Qa4 QQ QbT Qcu QJ Qac QcZ6 Qie Qia Qaa Qgn Qct QcZg QcZe QrS Qs6 Qar QaO QwY Qb8 QkN QuA Qy3 Q83 Qbfs QcZf Qba QcZu QcK6 Qbfx QjB QN QU.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YigA(start s en z t:S)child top p r tail base n:
YbR start s ->YaK s child top((p,r)::tail) ->
YCE s base n ->Yj4 s en ->
mapped z ->Ycj t ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl t=Yl u) ->
Yig8 s t ->YH p ->scratchStart<=w2n r ->w2n r+104<=w2n p ->
spendable z p<=spendable en p+spendable en child ->
YBs t base/\YEx s t n.
Proof.
intros Bank Current Meter Protection M(v&b&_&_&_&Stack)End Words Fr Lo Gap Paid.
destruct(Words child top p r tail Current)as(A&C&Obs&Len).
pose proof Stack as(V&B&_);unfold YF in V,A;rewrite A in V;injection V as<-;rewrite C in B;injection B as<-.
assert(Tail:spendable t p<=spendable z p).
{ change(spendable(Yl t)p<=spendable(Yl z)p).
destruct End as[Eq|(h&u&H&Run&U)];[rewrite Eq;reflexivity|].
assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya3 u p r)by(change(Ya3(Yl u)p r);now rewrite<-U).
rewrite U,<-H;exact(proj2(Yh7o h u p r Mh L Fr Gap Run)). }
refine(Yh7m start s en t child top p r tail base n Bank Current Meter Protection A C _ _
(N.le_trans _ _ _ Tail Paid)).
all:pose proof(proj1 Protection)as High;change(w2n Yz)with scratchStart in High.
- intros a H;rewrite Obs by exact H;symmetry;apply High.
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia.
- rewrite Len;unfold Yj;symmetry;apply High;destruct Fr as(_&Hi&_).
change(w2n p+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Section Cleanup.
Context(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Lemma YigB(start pre en:S)child0 rec0 p0 prev0 tail:
YbR start pre ->YaK pre child0 rec0((p0,prev0)::tail) ->
YH p0 ->Yj4 pre en ->Yk8 en p0 prev0.
Proof.
intros Bank Chain Fp Hentry.
pose proof(YfG1 start pre child0 rec0 p0 prev0 tail
(Yg0w start pre Bank)Chain)as Bk.
destruct(proj1(YcNK pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yj en p0 i=Yj pre p0 i).
{ intros i Small;unfold Yj;rewrite(proj1 Hentry).
- reflexivity.
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yiq,Ybi;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side.
Qed.

Definition YigC(x:S) (cut:N):=
(forall mid ep en z result child rec p r kind m tail,
reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkW=Some(ValWord(n2w 0)) ->
reached Ybv mid YfL ep ->Yl en=Yl ep ->
reached YfL ep Qcx.finish_body en ->mapped en ->Yaw en ->Yj4 x en ->
Yry x en child rec p r kind m tail ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->cut<=clock z ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(kind=n2w 2 ->forall sn t,reached Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")m ->
evaluate(Ycr,sn)=(None,t) ->cut<=clock t ->
returned_deposit en en t child m ->
YieV en t child rec m bs tx msg fence first[(p,r)])).

Lemma YigD(start x y:S)base credit j:
mapped x ->YbM bs tx log bo arr floor ->Yaw x ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall p rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word p ->holds(suspended_output p rec)(memory x)) ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
Yi07 x bs tx msg fence first ->YbR start x ->Ycj y ->YCE x base credit ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
YbS(dec_clock x)y j ->Yig8 x y ->YigC x(clock y) ->
YBs y base/\YEx x y credit.
Proof.
intros M Geo Links Packet Journal Outputs Storage Created Bank St Meter Run On Clean Words Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&
Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof Bank as(ev&cur&rest&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(Act&C&_).
pose proof(Storage ev cur rest(conj Act(conj C Spill)))as Head.
destruct(Y9A mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mid Geo(Yce x mid Eq Links)
(Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Eq Head)Epi)as(Ge&Prot&_).
pose proof(Yoy x mid en(Ymx x mid Eq)
(Yoy mid ep en Prot(Ymx ep en Same)))as Protection.
destruct(YYj start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yce ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
pose proof(Yn _ _ _ _ _ _ Hit(Yn _ _ _ _ _ _ A At))as SitePath.
pose proof Parent as(_&_&_&_&Lo&Between&Room&Fr&Gap&_).
assert(Low:scratchStart<=w2n r)by lia.
pose proof(YigB start x en child rec p r tail Bank(proj1 Parent)Fr Protection)as RoomBank.
assert(Debit:forall result,evaluate(Qcx.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
spendable z p<=spendable en p+spendable en child).
{ intros result Call Flow.
pose proof(Site mid ep en z result child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(Ya6 _ _ _ _ _ _ _ _ SitePath Run Call)Flow)as Creation.
destruct(Yidt start x mid ep en child rec p r tail kind m bs pl rows n bo arr tx log buf msg fence first floor
M Bank Parent Packet Journal Geo(Storage child rec _(proj1 Parent))Eq Epi Same
(Outputs p rec(proj1(proj2(proj1 Parent))) (proj1(proj1(proj2 Parent)))))as(Park&Ready).
destruct(classic(kind=n2w 2))as[K|K].
{ subst kind.
exact(Yie2 x en z bs pl rows n bo arr tx log buf msg fence first child rec p r m tail result(clock y)
Parent Me(Yie1 x en bs pl rows n bo arr tx log buf msg fence first
child rec p r m tail(clock y)Parent Me RoomBank Ready(YieX start x en bs pl rows n bo arr tx log buf msg fence first floor
child rec p r m tail(clock y)Me Bank Protection Parent Gen Geo Ready Park
(Yi08 start x mid ep en bs tx msg fence first(proj1 Mid)Eq Bank Created Epi Test Same Prot)
(Creation eq_refl)))Flow Call
(Ya6 _ _ _ _ _ _ _ _ SitePath Run Call)). }
exact(Yidx x en z bs pl rows n bo arr tx log buf msg fence first child rec p r kind m tail result
Parent K RoomBank Me Ready Flow Call). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- pose proof(Debit _ Call
(or_introl(ex_intro _ rv eq_refl)))as Pay.
exact(YigA start x en z y child rec p r tail base credit Bank(proj1 Parent)
Meter Protection(YQ _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Words Fr Low Gap Pay).
- pose proof(Debit _ Call
(or_intror(ex_intro _ exn eq_refl)))as Pay.
refine(YigA start x en z y child rec p r tail base credit Bank(proj1 Parent)
Meter Protection(YQ _ _ _ _ Call Me)St _ Words Fr Low Gap Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qvm.

Module QkO.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YOc {F}(s:state 64 F)dir lo hi(small large:word 64->N->Prop):
(forall p len,small p len ->large p len) ->
Ye3 dir lo hi small s ->Ye3 dir lo hi large s.
Proof.
intros Incl(h&ps&rs&zs&ix&Ptr&Fr&RegionSpan).
exists h,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick&RegionBounds).
exact(conj(Incl p len Pick)RegionBounds).
Qed.

Definition YigE(start head:state 64 HostMemory.HostMemory)lower(Live:state 64 HostMemory.HostMemory->Prop)
bs pl rows n bo arr tx log buf msg fence first:=
forall cut x,lower<cut ->cut<clock x ->YqX head cut ->
QbB.driver_prefix head x ->Yao Yar x=true ->live_history Live head x ->Live x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
YigC bs tx msg fence first x cut.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Local Abbreviation S:= (state 64 HostMemory.HostMemory).
 
Definition YigF(x:S):=
Ye3 dir(w2n arr+128) (w2n tx)owns x/\
exists sel,Ye3 dir(w2n arr+128) (w2n tx)sel x/\Ygj sel x/\
forall b len,sel b len ->owns b len.

Definition YigG(start head a:S)(op:word 8)lower:=
exists pre,QbB.driver_prefix head pre/\Yao Yar pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\live_history L head pre/\
Yhf start head bs pl rows n bo arr tx log buf msg fence first L pre/\
YhP bs pl rows n bo arr tx log buf msg fence first pre/\
((w2n op=60 \/List.In(w2n op)YmX) ->Yd8 a) /\
YigF pre.

 
Definition YigH(s:S)lower cut:=
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a cut ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Definition YKp(start s:S)lower:=
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YigG start s a op lower ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).


Definition YigI(start s:S)cut:=
forall x,live_history L s x ->Yao Yar x=true ->cut+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x/\
YhP bs pl rows n bo arr tx log buf msg fence first x/\
YigF x.

Theorem YigJ(start s:S)lower:
code start=Yi ->reached QG.entry_call start driver s ->
YKp start s lower ->
(forall cut,lower<=cut ->Ykb s cut L ->
YigH s lower(cut+1) ->YigI start s cut) ->
forall cut,lower<=cut ->Ykb s cut L ->YigH s lower cut.
Proof.
intros Code At Writers Build.
enough(All:forall budget:nat,forall cut,lower<=cut ->clock s<=cut+N.of_nat budget ->
Ykb s cut L ->YigH s lower cut).
{ intros cut Le;exact(All(N.to_nat(clock s))cut Le ltac:(lia)). }
induction budget as[|budget IH];intros cut Le Size Fuel.
- intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Tick&Same&Hist).
pose proof(YaE _ _ _ _(Yck s pre Past));lia.
- assert(Previous:YigH s lower(cut+1)).
{ apply IH;[lia|lia|].
intros x Past On Tick;exact(Fuel x Past On ltac:(lia)). }
pose proof(Build cut Le Fuel Previous)as Heads.
intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Tick&Same&Hist)Live.
refine(Writers a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time _ Live).
destruct(Heads pre Hist On Tick)as(Active&Storage&Limit).
exists pre;refine(conj Past(conj On(conj _(conj Same(conj Hist(conj Active(conj Storage(conj _ Limit))))))));[lia|].
intro Need;exact(proj1(YGa start a pre Code
(Yn _ _ _ _ _ _ At Hit)Same(Fuel pre Past On Tick Hist a op Same Hit Fetch(or_intror Need)))).
Qed.
Lemma YigK input ctxt s0 k sys(s:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->code start=Yi ->reached QG.entry_call start driver s ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
Y7 s bs tx msg fence first owns ->Yi4 s msg owns ->
(Yne(Yc4 s) ->YoI s bs msg(Yc4 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym5 owns s ->
YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 s)) ->
YlJ(Yc4 s) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
YigE start s lower L bs pl rows n bo arr tx log buf msg fence first ->
(forall cut,lower<=cut ->Ykb s cut L ->
(forall x,live_history L s x ->Yao Yar x=true ->cut+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yao Yar x=true ->cut+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdD L s a cut ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,Ygj sel s ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD L s a cut ->Ygj sel a) ->
forall x,live_history L s x ->Yao Yar x=true ->cut+1<=clock x ->
YigF x) ->
YKp start s lower ->
Ykb s lower L/\YigH s lower lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Seed Sys Path TimeSys Log Pending Limits Supply.
assert(Map:mapped start)by exact(conj Code(YR guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,Y7 x bs tx msg fence first owns ->YgDA x).
{ intros x(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
exists bs;split;[exact Bs|change(w2n Yz)with scratchStart in Hi;lia]. }
assert(After:w2n log+YJ<=w2n tx)by(destruct Geo as(_&JEnd&Gap&Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Build:forall cut,lower<=cut ->Ykb s cut L ->
YigH s lower(cut+1) ->YigI start s cut).
{ intros cut Le Fuel Dispatch.
assert(Uc:YD QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->cut<=clock b ->YdD L s a(cut+1) ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End(pre&Prefix&Guard&Tick&Same&Hist)Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist)))))Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(Yiay bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel DispatchAt)as Step.
destruct(Yiaw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel Step DispatchAt)as(Regions&Heads).
destruct(Seeds cut Le)as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Uc1:YD QG.entry_call start(cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:YC QG.entry_call start(cut+1))
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->Y7 y bs tx msg fence first owns/\
Yam y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(Yej y bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
destruct(Yif0 input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front(proj1 Geo)After Bound Geo(fun z Pr G Time=>Fuel z Pr G ltac:(lia))Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&Motion&Steps).
assert(Every:forall x,live_history L s x ->Yao Yar x=true ->cut+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(YXU input ctxt s0 k s(cut+1)bs pl rows n bo arr tx log buf msg fence first L
D At(proj1 Geo)After(fun B=>Entry ltac:(lia))Packets Steps x Hist On T). }
assert(Storage:forall a,YdD L s a cut ->exists frames,
YfC bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&T&Same&Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Every x Hist On T ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->Y5h s(clock last-1)).
{ refine(YieY input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front(proj1 Geo)After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full&Stack&Own0&Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage
(fun sel=>Yibq s cut bs pl rows n bo arr tx log buf msg fence first L sel M
Storage Moves)x Hist On T). }
pose proof(YigJ start s lower Code At Supply Build)as Derive.
assert(Banks:forall cut,lower<=cut ->Ykb s cut L ->
forall x,live_history L s x ->Yao Yar x=true ->cut<clock x ->Yhf start s bs pl rows n bo arr tx log buf msg fence first L x).
{ intros c Le Fuel x H On T.
apply(proj1(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x H On ltac:(lia))). }
assert(Chains:forall cut,lower<=cut ->YqX s cut ->
forall x,live_history L s x ->Yao Yar x=true ->cut<clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x).
{ intros c Le Prev x Hist On T.
pose proof(YV3 s c L Prev)as Fuel.
exact(proj1(proj2(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x Hist On ltac:(lia)))). }
assert(Cleanup:Yig6 start s lower L(Yhf start s bs pl rows n bo arr tx log buf msg fence first L)).
{ intros x y Prefix On Run Next Time Hist Lx Ly Past Active Arena base credit Meter Cap j Work Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Strong:clock y<clock x)by lia.
pose proof(Chains(clock y) (N.lt_le_incl _ _ Time)Past x Hist On Strong)as Store.
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&_&Layout&Residual).
assert(BW:Yig8 x y).
{ refine(Yig9 input ctxt s0 k lower s x y j D Layout _ _ Residual At Prefix On Run Next ltac:(lia) (proj1(proj1 Active))Clean).
- intros p w f args b ls sh C0 S A E B;exact(U p w f args b ls sh C0 S A E ltac:(lia)).
- intros tag w sp fp S B;exact(P tag w sp fp S ltac:(lia)). }
exact(YigD bs pl rows n bo arr tx log buf msg fence first floor start x y base credit j
(path_mapped _ _ _ _ M(Yck s x Prefix))Geo(proj2(proj1 Lx))
(proj1(proj2 Active)) (proj2(proj2(proj2 Active))Prefix Lx x eq_refl)
(proj1(Residual s x y j At Prefix On Run Next Clean ltac:(lia) (proj1(proj1 Active))))Store
(Yi0A bs tx msg fence first x(proj2(proj1 Active))) (proj1(proj1 Active)) (proj2 Ly)Meter Run Next Clean BW
(Pending(clock y)x Time Strong Past Prefix On Hist Lx Active Store)). }
pose proof(Yif2 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys Front U P Log After
(Yif3 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys U P Chains
(Yif7 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path Seeds
(Yif9 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first owns L
D Map Sys Path TimeSys U P Query0(fun x Live=>proj1(proj1(proj1 Live)))
(YifE input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path U P Seeds
(YifN input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys U P
(Yig7 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path U P TimeSys Seeds
(fun x Live=>ex_intro _ owns(conj(proj1(proj1(proj1 Live)))Query0))Cleanup)))))))as Debits.
assert(Move:YieZ start s lower L(YbR start)).
{ intros x y Pfx On Run Next Time Hist A B Prev _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
exact(Debits x y Pfx On Run Next Time Hist A B Prev
(Banks(clock y)ltac:(lia) (YV3 s _ L Prev)x Hist On ltac:(lia))). }
enough(Fuel:Ykb s lower L)by exact(conj Fuel(Derive lower(N.le_refl _)Fuel)).
intros last Past On End History.
assert(Prev:YqX s(clock last-1)).
{ refine(Yiea input ctxt s0 k s lower L(clock last-1)D Map At U P Seed ltac:(lia)_(fun c Le F x H G T=>proj1(proj1(Banks c Le F x H G T)))Move).
intros x Prefix Guard Time.
pose proof(Yibn L s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E Live Succ];subst.
- destruct(Block s Reg)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
- exact(Block x(proj1(proj1(proj1(Succ Guard))))). }
exact(YV3 s _ L Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End QkO.

Module Qcaf.
Import QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Theorem YigL start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)) ->
forall x a ep en z result child rec parent prev pm tail,
QbB.driver_prefix head x ->L x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x ->
Yl a=Yl x ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
Yl en=Yl ep ->mapped en ->Yj4 x en ->
reached driver head Qcx.finish_body en ->
Yry x en child rec parent prev(n2w 2)pm tail ->
evaluate(Qcx.finish_body,en)=(result,z) ->lower<=clock z ->
forall mid,returned_deposit en en mid child pm ->
YieV en mid child rec pm bs tx msg fence first[(parent,prev)].
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev pm tail
Prefix Lx((Bank&_) & (Full&Floor&Own&_) &_&Journal)
Same Epi Entry Me High At
(Chain&_&_&Fc&LowRec&Gap&Ahead&Fr&RoomP&_)
Run Time mid Ret.
pose proof(Yck head x Prefix)as Loop.
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
assert(ZeroX:Yj x child 160=panSem.Word(n2w 0)).
{ pose proof(proj1 Ret)as Clean.
unfold Yj in Clean;rewrite(proj1 High)in Clean;[exact Clean|].
change(w2n Yz)with scratchStart.
destruct Fc as(Low&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(A:YF a child)by(change(YF(Yl a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yj a child 160=panSem.Word(n2w 0))by(change(Yj(Yl a)child 160=panSem.Word(n2w 0));rewrite Same;exact ZeroX).
pose proof(eq_trans Entry(eq_trans(Yhzy a ep child(proj1 Ma)A Z Epi)Same))as Frame.
destruct(Journal Prefix Lx en Frame)as(_&_&_&_&_&_&_&Names).
pose proof(Yf9 x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(proj1(proj1 Lx)))as Reg.
pose proof(proj2(proj1(Yia start x bs tx msg fence first Full Floor Own))child rec _ Chain)as Reserve.
pose proof Bank as(ev&slot&frames&root&stack&Ex&_).
pose proof(proj1 Ex)as(E&Cur&_).
unfold YF in E;rewrite(proj1 Chain)in E;injection E as<-.
rewrite(proj1(proj2 Chain))in Cur;injection Cur as<-.
pose proof(proj1(proj2 Ex))as(base&cap&top&_&_&Cursor&Limit0&_).
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ exact(conj(YgG en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me Reg Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Setter en At Names u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as((Move&Keep) &Preserve&Caller).
assert(Order:forall q:word 64,w2n rec<=w2n q ->Y04 u q).
{ intros q LimitQ.
destruct(proj1 Ex)as(_&_&_&base0&h&cap0&fp&sp&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
rewrite S0 in Cursor;injection Cursor as<-.
exists fp,sp;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros q Q;exact(proj2(Preserve q ltac:(lia)(Order q Q)))|].
destruct Geo as(_&_&_&Tx&_).
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|].
split;[exact Caller|split;[lia|split]].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p r[I|[]]b size Rel q Cell;injection I as<- <-.
destruct Reserve as(O&R&Seg).
assert(Old:Yev x parent b size)by(change(Yev(Yl en)parent b size)in Rel;now rewrite Frame in Rel).
destruct(Seg parent prev(or_intror(or_introl eq_refl))b size Old)as(Held&Above).
refine(Keep O(Pass O(Ya1 x en _ _ _ _ _ Frame O R))b size q Held _ Cell).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.

Theorem YigM start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)) ->
YigE start head lower L bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Owned Room Bound Geo Setter cut x Before After Past Prefix On Hist Lx
Active Storage
a ep en z result child rec parent prev kind pm tail Hit Same Epi Test Path Entry Here Me Links High
Parent
Run Time Flow Kind sn mid Reach Eq K Kid Msg Pre TimeM Ret.
pose proof(Yck head x Prefix)as Loop.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Inside Hit)
(Yn _ _ _ _ _ _ Path Here))as At.
subst kind.
exact(YigL start head lower M Owned Room Bound Geo Setter x a ep en z(Some result)
child rec parent prev pm tail Prefix Lx Active Same Epi Entry Me High At Parent Run ltac:(lia)mid Ret).
Qed.
End Driver.
End Qcaf.

Module Qcag.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOe QwB QQ5 QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8.
Open Scope N_scope.
Import QSR QhE QAs Q93 QDO QS2 QLD Qay Qat QaE Qcp Qas Qkk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qk8 QcZ.
Lemma YigN {F}(en sn:state 64 F)rec child parent prev kind message:
lreach(Yh guestFn_finish_child)en Ycr sn ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->
YiQ en rec parent prev kind message ->
Ya sn(strlit "child")child/\Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")message.
Proof.
intros R Cur Act(_&_&Tag&Msg).
pose proof(Qa2.lr0(Yh guestFn_finish_child)en)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)en bd en)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Ycr<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfu3 _ _ _ NW Rl)as ->.

change(FLOOKUP(globals en)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals en)(strlit "ev")=Some v0)in Ev0;rewrite Act in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?st _=Some _=>
assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec 16 kind v2 H Tag Ev2)as K;subst v2;clear H
end.
lazymatch type of Ev3 with eval ?st _=Some _=>
assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec 40 message v3 H Msg Ev3)as Q;subst v3
end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End Qcag.

Module Qcah.
Import Qgd Qap Qcaf Qcag QcZg Q7b QcZe QcZ6 Qie Qia QcK6 Qkt Qmq Qbe Qa4 QwT Qiv Qh0 Qa2 QjB QU QcZ QaO QwY Qcg Qar Qdg QbB Qjf QUF Qqp QcZu Qbfx Qd1.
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
Import Qb6 QY QdC Qcx QZ QaF QcO QQ QaL Qcm Qab Qcu QJ QaV Qac QcZS Q6Q QkO QcK4 QlZ QcJ QiI Qkm Qaa QN Qaz Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.



Theorem YigO start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall en,reached driver head Qcx.finish_body en ->Ybt en log ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yqx u v/\Yaw v)) ->
forall a ep en z result child rec parent prev,
YdD L head a lower ->L a ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
reached driver head Qcx.finish_body en ->mapped en ->Yaw en ->
evaluate(Qcx.finish_body,en)=(result,z) ->lower<=clock z ->
YEK en child rec parent prev ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
evaluate(Ycr,sn)=(None,mid) ->lower<=clock mid ->
YidC en mid child rec parent prev[]bs tx msg fence first/\Yidy en mid bs tx msg child.
Proof.
intros M Owned Room Bound Geo Setter a ep en z result child rec parent prev
(x&Past&On&Tick&Same&Hist)Ga Heads Storage Epi Test Entry Site Me Links Run Time Facts
sn mid Path Eq Kind Pre Cut.
pose proof(Heads x Hist On Tick)as Active.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
assert(Lx:L x).
{ destruct Ga as((R&W) &ev&slot&Fr&Small&Gap&Stack).
split;[split;[exact(Yf9 a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Same)R)|exact(Yce a x(eq_sym Same)W)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya3(Yl x)ev slot);rewrite<-Same;exact Stack. }
assert(High:Yj4 x en/\Yj4 a ep).
{ destruct Bank as(ev&slot&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On Tick ev slot tail(conj A(conj C Spill)))as Head.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(proj2(proj1 Ga)) (Yh2 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(conj(Yoy x a en(Ymx x a Same)
(Yoy a ep en Protected(Ymx ep en Entry)))Protected). }
destruct High as(High&Protected).
destruct(YYj start x ep en Bank Test Entry High)
as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&_).
unfold YF in Act;rewrite Act in H2;injection H2 as<-.
rewrite Cur in H3;injection H3 as<-.
rewrite(proj1 Link)in H4;injection H4 as<-.
destruct(YigN en sn slot kid par prev0 kind pm Path Cur Act Link)as(Ch&Tag&Msg).
unfold Ya in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
assert(Output:holds(suspended_output par slot)(memory x)).
{ refine(holds_local _(memory en)(memory x)_ H26).
intros q[(i&I& ->)|(i&I& ->)];symmetry;apply(proj1 High);change(w2n Yz)with scratchStart;
destruct Fr as(_&End&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite Yq by(cbn in I;lia);lia. }
destruct(Yidt start x a ep en kid slot par prev0 tail(n2w 2)pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage x Hist On Tick kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
pose proof(Yi08 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank
(Yi0A bs tx msg fence first x Keys)Epi Test Entry Protected)as Frames.
assert(Effect:Yidz en bs tx msg fence first kid slot par prev0 pm lower).
{ refine(YieX start x en bs pl rows n bo arr tx log buf msg fence first floor
kid slot par prev0 pm tail lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(YigL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter
x a ep en z result kid slot par prev0 pm tail Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid(Yac _ _ _ _ Path)Eq Tag Ch Msg Pre Cut)as((Words&Kept&Move&Parked) &Reads&_).
split;[|exact Reads].
split;[exact Words|split;[exact Kept|split;[exact Move|]]].
intros p r[I|[]];injection I as Eq1 Eq2;subst p r;exact(Parked par prev0(or_introl eq_refl)).
Qed.
End Driver.
End Qcah.

Module Qcai.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcM Qbld Ql3 Qax QaX Qbe Qcs QbN QcG QcO QbB Qa4 QaL Qft QfO Qao QJ QcTl QpL QaS Qfc Qaa QN Qab QeG Qah QbR Qcm QfT Qiv QdV Qad Qaq QQ Qac Qae QrG Qaf Qkp QmQ Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")Yhh)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")Yhh YV=true/\
forallb(entry_ok(Yag false)Yhh)(functions guestAst)=true/\
keeps_key(Yag false)Yhh YV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QvL QlD Q8v QlG QmL QwD Qdf.







 
End Qcai.

Module QVY.
Import Base Classical.
Import words.
Import panSem.
Import Q8a QUz QNG Qcj Qas QY QaH.
Open Scope N_scope.

 
Lemma YigP {F}(s:state 64 F)bs arr hp q c len:
Yhbe s bs arr ->YzM s bs(Yx q) ->
YaB s hp q ->YZ q c len ->w2n arr+128<=w2n c.
Proof.
intros((bw&Slot&ns&nx& (_&Nodes) & (_&Next) &Values) &_)
(tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value)Ready Seg.
rewrite Slot in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value)
(YtS s hp q c len(YaQ s hp q Ready)Seg)).
Qed.
End QVY.

Module QM3.
Import Qxs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA Ql7 QcM Qol Qb4H Qb6 Qqp Qbae Qar QY Qd1 Qah QQ Qfy QpL Qia QN Qaq Qas Qm1 Qad QcZy QbpH QvW QtW Qd5 QsF QmT QJ Qac Qct QdC QfJ QaI QuM QGv Qw7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YF2 {F}(item:table_instance)(seed:word 64->N->Prop)(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists hp0 outer sources hp old fresh warm,
(forall p k,seed p k<->YdG(Ydz arr)item p k \/YdB sources p k) /\
Yo t hp0/\Yix t tx hp0 outer sources/\
Yic t hp0 sources(YdB sources) /\
(forall w q,YaC before w q ->Yav(YdB sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
forall row,List.In row sources ->Yau row=32 ->
low<=w2n(Yx row) /\
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.

Theorem YigQ {F}(item:table_instance)low(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
YsX low t before bs pl rows n bo arr tx log buf msg fence first ->
exists seed,YF2 item seed low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h&outer&src&hp&old&fresh&warm&Rows).
exists(fun p k=>YdG(Ydz arr)item p k \/YdB src p k).
exists h,outer,src,hp,old,fresh,warm;split;[intros;reflexivity|exact Rows].
Qed.
End QM3.

Module Qcaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qpf Qw7 Qboe Q95 Qs9 Qaq Qad.
Open Scope N_scope.

 
Definition YLN(buf tx packet p:word 64)k:=
w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/w2n packet+96<=w2n p).

Lemma YigR(bs arr buf tx packet cut:word 64)item:
w2n bs<w2n cut+176 ->Ym8 bs arr tx packet item ->
(forall p k,YdG cut item p k ->w2n buf+64<=w2n p) ->
forall p k,YdG cut item p k ->YLN buf tx packet p k.
Proof.
intros Low Bands Floor p k J;split;[exact(Floor p k J)|].
destruct J as(Seg&H);specialize(Bands p k Seg);lia.
Qed.

Lemma YigS(buf tx msg packet p:word 64)k:
w2n tx+72<=w2n msg ->w2n msg+176<=w2n packet ->YLN buf tx packet p k ->
YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k/\YU p k packet 96.
Proof. unfold YLN,YU;intros;lia. Qed.

Lemma YigT {F}(s t:state 64 F)ws bs pl cut item next hp buf tx packet:
Yo s hp ->w2n packet+96<=w2n hp ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
(forall p k,YdG cut item p k ->YLN buf tx packet p k) ->
Yg3 t ws bs pl cut(YgN s t(YdG cut item))next ->
Yg3 t ws bs pl cut(YLN buf tx packet)next.
Proof.
intros H Fit Low High Old Data.
refine(Ywx t ws bs pl cut _ _ next Data _).
intros p k _[Prior|(_&_&From&_)];[exact(Old p k Prior)|].
pose proof(From hp H);unfold YLN;lia.
Qed.

Lemma YigU {F}(s:state 64 F)ws bs pl cut item buf tx packet:
w2n tx<=w2n packet ->Yg3 s ws bs pl cut(YLN buf tx packet)item ->
Yg3 s ws bs pl cut(fun p k=>YU p k packet 96)item.
Proof.
intros T Data;refine(Ywx s ws bs pl cut _ _ item Data _).
intros p k _(_&Gap);unfold YU;lia.
Qed.
End Qcaj.

Module Qcak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qc88 QOv Qfn QM9 QtW Qboy QIP QAJ.

 
Definition Y3V {F} cut(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall p k,YdG cut item p k ->
(forall b len,Yvi s sources b len ->YU b len p k) /\
forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->forall b len,YZ ix b len ->YU b len p k) /\
Y7 s bs tx msg fence first(YdG cut item) /\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Ylu X s dir packet h ps rs zs/\
forall p k,YdG cut item p k ->Ycw ps rs zs p k).
End Qcak.

Module QHo.
Import Qcaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QNV Qfn QRc QV4 Qcj Qvo Qkj QCn QaI QtW.

Import Qc8i Qcak Qboe.

Import Qb9.
 
Definition YigV {F}(mid:state 64 F)ws bs pl cut(tx:word 64)item:=
forall original,Yg3 mid ws bs pl cut(YdG cut original)original ->
forall p k,YdG cut item p k ->w2n p<w2n tx ->YdG cut original p k.

Lemma YigW {F}(s:state 64 F)ws bs pl cut tx item:
Yg3 s ws bs pl cut(YdG cut item)item ->
YigV s ws bs pl cut tx item.
Proof.
intros(_&_& (_&A) &_&_& (h&R) &_)other
(_&_& (_&B) &_&_& (g&Q) &_).
rewrite A in B;injection B as Same.
pose proof(Ya7 s h g item other(YaQ s h item R)
(YaQ s g other Q)Same)as Eq.
subst other;intros p k J _;exact J.
Qed.

Definition Y3W {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:=
88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg3 s ws bs pl cut X item/\
((forall p k,YdG cut item p k ->YLN buf tx packet p k) /\
YigV mid ws bs pl cut tx item) /\
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.

Lemma YigX {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources ws item:
let High:=YdG cut item in
88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall p k,High p k ->X p k) ->
Yg3 s ws bs pl cut High item ->
(forall p k,High p k ->YLN buf tx packet p k) ->
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
Y3W cut s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros High Low W Cover Data Clear A.
split;[exact Low|exists ws,item].
exact(conj W(conj(Ywx s ws bs pl cut High X item Data(fun p k H _=>Cover p k H))(conj(conj Clear(YigW s ws bs pl cut tx item Data))A))).
Qed.
End QHo.

Module Qcal.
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
Import Qir Qc2z QbNU QCM QaXH Qb5 QcX QbV Qb0 QY Qah QU QbC Qaj QaM QaY QQ Qab Qai QdR Qb5h Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Import Qc30 Qpf QcM QpL Qcj Qb9 QbNV.

 
Lemma YigY input ctxt s0 k lower out pl p s ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->
reached Yas out p s ->YaC s ws item ->w2n pl+64<=w2n ws.
Proof.
intros D start U P At Cut Pl Path(h&_&_&_&_&Key&_).
destruct(output_payload_world input ctxt s0 k lower out pl D U P At Cut Pl)as(w&W&End).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)Yas out p s C eq_refl Path)),W in Key.
injection Key as<-;lia.
Qed.

Lemma YigZ {F}(s:state 64 F)ws bs pl0 pl cut X item:
w2n pl+64<=w2n ws ->YaC s ws item ->
Yg3 s ws bs pl0 cut X item ->Yg3 s ws bs pl cut X item.
Proof.
intros Low(h&_&_&_&_&_&_&_&Older&Ready)
(_&Place&Slot&Size&Order&Table&Loc&High).
refine(conj Low(conj Place(conj Slot(conj Size(conj Order(conj Table(conj _ High))))))).
intros b len Seg.
destruct(Loc b len Seg)as[(_&Stop)|Upper];[left|now right].
pose proof(proj1(YIt s h item b len(YaQ s h item Ready)Seg)).
split;lia.
Qed.
End Qcal.

Module Qcam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QXz Qb7Y Qbnf Qc3h Qb7J QaA Qbp0 QbV Q65 Qc3g QeG Qar QhV QY QT QU Qau QbG Qan QZ Qaj QfH Qb7H Qb66 QCS Qb7d QbKP Qboy QQ QLb QAJ QcB QTt Qab Qai Qbs Qb7n Qbok Qbou ProtectedGlobal Qaf QJ QaV Qac QSA QcTc QcTb Qbz QYf QBh QeH Qjz Qaa QGO QaI QN QO3 Qas QG Qaz QzK QsX Qad Qc4a.
Open Scope N_scope.
 
Theorem window_miss_carry(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>Ykq b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yrq false)s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby s msg ->
Ye0 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
Yxj s dir buf tx reserve ->Ysh s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->
evaluate(Yrq false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye7E false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhY g aw addr)by(change(YhY(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
pose proof(Yfqu input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnK s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnK m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yn _ _ _ _ _ _ Full A)as AR.
destruct(Yh3U input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YpE s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YIs s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(YiPO reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y1V s g dir buf tx reserve En Span)(YK4 s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).

destruct(Yh3p s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh3g input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh3l _ _ _ _ Origin Ka)))).
destruct(Yh3p m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M
(Yae _ _ _ D)AR B Low Hi Align Key SlA Sa(YpE m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)
as(Sz&_&Ez&Kz&Iz).
exact(Yh3p z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
Theorem window_index_carry(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y u dir packet) /\ Yxj u dir buf tx reserve/\Ysh u bs/\Yaa(memory u)tx 40=Yaa(memory en)tx 40/\Yro en u in
let Carry:=fun u=>Ykq b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YdC x ->reached YdC x(Yh guestFn_idx_start_account)en ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBq en bs X ->Reg en X ->
aligned 3 buf ->Yby en msg ->
Ye0 en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->
evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yjr en bs tx msg owns X ->Yjr a bs tx msg owns X) /\YBq a bs X/\Yby a msg).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YIs u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y1V u v dir buf tx reserve E Span)(conj(YK4 u v bs E S)(conj(eq_trans(f_equal(fun z=>Yaa(memory z)tx 40)E)W)(YEs en u v OrU(YCW u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YRX a b bs tx msg owns X E(Cx Ce))(conj(Yf0I a b bs X E Mk)(YnK a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Move:forall a b,Yl b=Yl a ->Carry a ->Carry b).
{ intros a b E;exact(Yh3p a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u/\Ye0 u bs arr/\Carry u).
assert(Transfer:forall a b,Yl b=Yl a ->Full a ->Full b).
{ intros a b E(T&R&C);exact(conj(Fr a b E T)(conj(YpE a b bs _ E R)(Move a b E C))). }
apply(Move(Yl t)t(eq_sym(Id t))).
refine(YhUI false en buf Full Carry _ Me _ _ t ret KB
(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_&_&Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YLk a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(YvW g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhVL a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA
(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB&RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(YiPJ reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhUJ a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Ysh b bs).
{ apply(Yf1H a b bs Origin);[|exact(Yf1I b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEs en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yf0H a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(Yf0h a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh1G start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr&aw&Arg&Slot&Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaH=Some(ValWord nib))by(rewrite(Ylf input ctxt s0 k out a _ D Root OA),<-(Ylf input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yrq false)a)in Reach;pose proof(YaO _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
exact(window_miss_carry reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P
(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide
(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End Qcam.

Module Qcan.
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
Import Qc3V QaA QbV QeG Qar QhV QUc QY QT Qah QU QbG Qan Qaj QfH QxP Qb66 QQ Qa8 QcB QTt Qai Qaf QJ QaV Qac QMg Qjz Qeu Qaa QN Q1x Qas QG Qaz Qvo QaQ QfP Qco QbO Qbt QaW QN1 QBU QLL QcK.
Open Scope N_scope.
Local Abbreviation YTJ:=(While outer_guard YdC).
 

Theorem Yiga(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa b u tx/\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u/\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->reached YbN b YTJ first_head ->Yl first_head=Yl b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall x,reached YbN b YdC x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached YdC x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached YbN b YdC x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall x,reached YbN b YdC x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry b ->evaluate(YTJ,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(Yei b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybl b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))
as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(Yzm u v bs tx buf arr msg owns X E Mk)];exact(YWO reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YnK u v msg E Su)]|].
exact(Yvj b u v tx wanted(conj Dsc W)(YGS u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yl first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YGS b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yl first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YFp YTJ first_head Inv2 YdC).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(Yio YdC account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(Yn _ _ _ _ _ _ Visit It)as At.
pose proof(YeDG b x tx(Yx item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)YbA=Some(ValWord buf)).
{ rewrite(proj2(Yak _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out x _ D Root(Yn _ _ _ _ _ _ OutB At)),<-(Ylf input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaO _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YiPT reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(Yvj b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(YbkE YTJ first_head Inv2 outer_guard YdC Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
Theorem Yigb(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall x,reached YbN b YdC x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached YdC x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached YbN b YdC x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall x,reached YbN b YdC x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry b ->
evaluate(YbN,b)=(None,final) ->
exists mid,reached YbN b Yb3 mid/\(Inv mid/\Carry mid) /\
(Ypz mid ->Yl final=Yl mid) /\exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as C.
destruct(YeCd b final C Run)as(first_head&mid&Visit&Entry&Loop&Tail&Empty&Last).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(Yiga reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End Qcan.

Module Qcao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import QXz Qayr QaA QgG QbV Qbd QbR Qes QeG Qar QhV QnS QY QT Qah Qb70 Q95 QU QbG Qan Qaj QfH QauS QQ Qa8 QmF QAJ QcB Qab Qai QdA QJ Qb9 QSA QcTZ QMg QcTd Qbz QBh QeH Qjz Qaa QaI QaxV QN QO3 Q1x Qaq Qas QG Qaz Qvo QzK QaQ Qco QbO Qad Qbt QaW Qcj Qayt QN1.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yag true)YeEZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 

 

Theorem Yigc {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->
Ykq b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->
Ybz u msg ->Ybz z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime&Cat) &_).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions& (_&Slab) &_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(top&more&rs&zs&Grow&_&End&Keep).

apply(Yrj u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YB in*;lia].
Qed.
Theorem Yigd(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm u bs tx buf arr msg owns X ->
YsF reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Ybz u msg ->Ybz fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YiPG reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(YgN u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yezu u fin hp top X H T))as(_&Origin&_&_).
set(key:=YE bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybe u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YZ q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(Yezm u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).

apply(Yrj u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia.
Qed.
Theorem Yige(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YdC x ->reached YdC x(Yh guestFn_idx_start_account)u ->
FLOOKUP(globals u)YbA=Some(ValWord buf) ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBq u bs X ->
YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->Yby u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YsF reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
Ybz u msg ->Ybz fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
assert(Initial:YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X u dir packet) /\ Yxj u dir buf tx reserve/\Ysh u bs/\Yaa(memory u)tx 40=Yaa(memory u)tx 40/\Yro u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(YCW u u eq_refl))))).
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).

set(K:=fun(b:word 64)(len:N)=>b=msg/\len=176).
assert(KBd:forall h b len,Yo u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in*;change(w2n YG)with 2701132496 in*. lia. }
assert(KBf:forall b len,K b len ->YU b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yo u h ->Ybe u h r ->Yj u bs 72=Word(Yx r) ->Yav K r).
{ intros h r Hh R Gr72.
destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj u bs 72=Word(Yx q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Ya7 u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia. }
assert(KAI:forall h r,Yo u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx r)) ->Yav(Yum K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YU in*;lia.
- destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(r=ai).
{ apply(Ya7 u h hc r ai(YaQ u h r R)(YaQ u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(YiPV reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(Yrj u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End Qcao.

Module Qcap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qayr QaA QbV QbR QeG Qar QhV Qc4L QnS QY QT Qah Qc4G Qc4I QU Qb5w QbG Qcr Qan QZ Qaj QfH Qb66 QauS Qc3T QQ Qa8 QAJ QcB Qab Qai QdA Qbs Qaf QJ Qac QMg QYf QeH Qjz Qf3 Qaa QV4 QaI QaR QN Q1x Qb63 Qaq Qas QG Qaz Qvo QsX Qco QbO Qad Qcj Qayt QN1 Qc4J QWZ Qc4V.
Open Scope N_scope.
 

Theorem Yigf(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YG)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YdC x ->
w2n buf+64<=w2n tx ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YE bs)+52<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->
Ye0(Yl caller)bs arr ->Ye0((Yl fin))bs arr/\(forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan BufTx Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X&Inc&T&Mk) &Sc) &_&_).
destruct(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
pose proof(YpE(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(YhUu u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_&Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(YpE fin(Yl fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(YhUw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qb5w.Yexb;lia)(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YB in G;destruct Ord as(Ob&_);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YB in G;lia).
change(memory fin y=memory(Yl caller)y).
rewrite(YhUw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qb5w.Yexb;lia)y Y88 YBuf Ky).
reflexivity.
Qed.

Theorem Yigg(reserve:word 64->N->Prop)(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YG)in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
reached Ybo en YbN b ->reached YbN b YdC x ->
sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached YdC x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
Ye0 u bs arr ->Ye0(z)bs arr/\(forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off/\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_)_ Ru.
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
destruct(YhUy start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv
M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_&Rz).
destruct(YZQ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group&Cat).
destruct(YeyX start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv
M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep&_).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YB in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.

Theorem Yigh(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YG)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YdC x ->
FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
aligned 3 buf ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->
Ye0(Yl caller)bs arr ->Ye0((Yl fin))bs arr/\(forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_&Sc) &_)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhU1 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)YbA=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))YbA=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaH=Some(ValWord nib));now rewrite Fr).
pose proof(YpE(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(YhV1 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yrx x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnK(Yl caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)
as((_&Obs) &Rf&Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(YpE fin(Yl fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yl caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in*;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold Ybq,journal_output_regions,YKd;right;right;right;left;left;right;left;split;reflexivity|unfold YB;lia].
Qed.
Theorem Yigi(reserve:word 64->N->Prop)(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YG)in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
reached Ybo en YbN b ->reached YbN b YdC x ->
sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached YdC x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->
Ykq b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
Ykq b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_) (((Y&_&Rz&_) &_) &_)Inside(SlabU&Ex&Kb&Kai).
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/sources p k).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct(YhVE start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0
M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next&CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YhVF start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources
M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt&Cat).
pose proof Rt as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&StrongU&Sep&Name&Width&Start&Ready&Away&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeay start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(Yeb7 u tx h old fresh _ parts records zones T Group Sep Key))
as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Closed:keeps_key(Yag false)YeEZ cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yap _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YFJ u z h hz index q(YaQ u h index Ready)
(YaQ z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yx index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End Qcap.

Module Qcaq.
Import QDA.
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
Import Qayr QaA Qc2v QbV Qc4e Qc4i QeG Qar QhV QnS QT Qc4c QbG Qan QI1 Qaj Qg6 QfH QxP Qb66 Qc3T QQ Qa8 QmF QAJ QcB Qab Qai QJ Qac Qcam Qcan QMg Qcao Qdr Qcap Qjz Qaa QaR Q1x Qaq QG Qaz Qvo QzK Qy6 QxF QfP QsX Qco QbO Qbnb Qc4d QLL.
Open Scope N_scope.
 

 
 

Theorem window_handoff_interval(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->Ybz u msg in
let Carry:=fun u=>Ykq b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->
evaluate(YbN,b)=(None,final) ->
exists mid,reached YbN b Yb3 mid/\(Inv mid/\(YcG b bs ->YcG mid bs) /\WarmAt mid/\Carry mid/\YkE b mid tx/\account_snapshot b mid bs tx/\Yod b bs bo arr tx buf lo mid/\(forall a,YB tx 72 a ->memory mid a=memory b a)) /\
(Ypz mid ->Yl final=Yl mid) /\exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yaj bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yh3p u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(Yigb reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcG b bs ->YcG u bs) /\WarmAt u/\Carry u/\YkE b u tx/\account_snapshot b u bs tx/\Yod b bs bo arr tx buf lo u/\(forall a,YB tx 72 a ->memory u a=memory b a))
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YTT b tx)(conj(Yjj b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(Ynh u v bs E(Link R))|];split;[intros Eq Fit;change(Ybz(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YDj b u v tx E Snap)|];split;[exact(YdZ b u v bs tx E Emp)|];split;[split;[exact(YLP u v bs tx buf arr E C1)|split;[exact(YpE u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhVQ start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base
(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build(Yn _ _ _ _ _ _ Xr At)Ex Msg
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(Yeau x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(Yigc start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YiPX reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(Yigg reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(Yigi reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YH6 b u z _ _ tx Snap Ex Outer)|].
split;[exact(Yci b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhU1 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)YbA=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))YbA=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaH=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YWO reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YLP(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(Ynh fin _ bs(Id fin)).
exact(YhVZ input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align
(YnK(Yl caller)u msg eq_refl Sc) (Ynh(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(Yigh reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap
(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybz fin msg);exact(Yige reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align
(YnK(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov
(conj RegU(conj SpanU(conj SepU(conj eq_refl(YCW u u eq_refl)))))Align
(YnK(Yl caller)u msg eq_refl Sc)(YpE(Yl caller)u bs _ eq_refl C2)
K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YOR u fin tx/\account_snapshot u fin bs tx) /\Yj8(Yl fin)bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YDj b fin _ tx(Id fin)).
exact(YH6 b u fin _ _ tx(YDj b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdZ b fin _ bs tx(Id fin)(Yci b u fin bs tx(YdZ b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YLP fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiPZ reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align
(YnK(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(Yigf reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
apply(Ynh fin _ bs(Id fin)).
exact(YhVS u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Ynh(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybz fin msg).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YWO reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(Yigd reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhVO u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su
(YpE(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YOR u fin tx/\account_snapshot u fin bs tx) /\Yj8(Yl fin)bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YDj b fin _ tx(Id fin)).
exact(YH6 b u fin _ _ tx(YDj b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdZ b fin _ bs tx(Id fin)(Yci b u fin bs tx(YdZ b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YWO reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YLP(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YLP fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiPY reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.

Theorem window_handoff_sources(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):
let Carry:=fun u=>Ykq b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->
Ybz b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->
evaluate(YbN,b)=(None,final) ->
exists mid,reached YbN b Yb3 mid/\(Inv mid/\(YcG b bs ->YcG mid bs) /\Ybz mid msg/\Carry mid/\YkE b mid tx/\account_snapshot b mid bs tx/\Yod b bs bo arr tx buf lo mid/\(forall a,YB tx 72 a ->memory mid a=memory b a)) /\
(Ypz mid ->Yl final=Yl mid) /\exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);lia. }
destruct(window_handoff_interval reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)
as(mid&Site& (At&Link&Order&Rest) &End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qcaq.

Module Qcar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qc88 QOv Qfn QM9 QtW Qboy QIP QAJ.

Import Qcak QSA.
Lemma Yigj {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop cut:word 64)X sources item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let High:=YdG cut item in
(forall p k,High p k ->Ykq b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p/\l=k)) ->
Yxj s dir buf tx High ->
(forall p k,High p k ->forall q l,YdB sources q l ->YU q l p k) ->
Y7 s bs tx msg fence first High ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Ylu X s dir packet h ps rs zs/\
forall p l,High p l ->Ycw ps rs zs p l) ->
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns High Carry Window Peer Tables Group.
split;[|exact(conj Tables Group)].
intros p k H;split.
- intros q l[I|(h&ix&Pt&Name&R&S)].
+exact(Peer p k H q l I).
+destruct(Window h ix Pt Name R q l S)as(_&_&_&Clear);exact(Clear p k H).
- intros h ix Pt Name R q l S.
destruct(Carry p k H)as(_&_&_&Kai).
destruct(Kai h ix Pt R Name p k q l(or_introl(conj eq_refl eq_refl))S);[now right|now left].
Qed.
End Qcar.

Module Qcas.
Import Qaz.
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
Import panLang.
Import extra.
Import QbV QT Qan QdE QcB QTt QJ Qcd QN QG QaA Qbs Qar QbG QxP QfP Qaq Qco Qad.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition YQs(ws bs a:word 64):=
(w2n ws+24<=w2n a/\w2n a+8<=w2n bs) \/YB bs 72 a.

Theorem Yigk input ctxt s0 k out build ws bs pl rows n bo arr tx log buf
fence first packet stop nib(floor:N):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let lo:=N.max(w2n nib+64)(w2n YG)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YbN build ->
FLOOKUP(globals build)YaH=Some(ValWord nib) ->Ya9 start ws ->
w2n bs+80<=floor ->w2n bs+80<=w2n buf ->w2n bs<=w2n arr ->
w2n bs+80<=w2n(YE bs) ->lo<=w2n bs ->
(forall a,YQs ws bs a ->104<=w2n a/\w2n a+8<=floor) /\
(forall a,YQs ws bs a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\
(forall a,YQs ws bs a ->YfM owns lo bs arr buf a).
Proof.
intros owns lo D start Out Here Nib(Sponge&_&_&w&K&Bound)Floor Buf Order Key Before.
rewrite(Ylf input ctxt s0 k out build _ D Out Here)in Nib.
change(FLOOKUP(globals(YcC start))YaH=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
unfold lo in*;change(w2n YG)with 2701132496 in*.
unfold YQs,YB.
split;[intros a A;lia|split;[intros a A;left;lia|]].
intros a A;split;[lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;unfold Ybq;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qcas.

Module Qcat.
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
Import Qdf QbR QdV Qj5 Qb9 Qac Qkp QN Qaq Qas Qad Qcj QnJ QOn Qrx QVK QWZ Qjz Qd7 Qty QcM QeH Qem QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem history_scan_region(b:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor
packet bytes msg fence first owns p k ws item:
registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YJT b dir ->YaC b ws item ->YZ item p k ->
(88<=w2n p/\24<=k/\forall h,Yo b h ->w2n p+k<=w2n h) ->
(forall h,Yo b h ->YhcU b h dir p k) ->
YdN b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>Ycw ps rs zs p k).
Proof.
intros(T&hp&parts&records&zones&old&fresh&ix&H&D&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pkt&Heat) &IX)
Layout Live Seg(Low&Sz&High)Buff.
destruct(YhcV b hp dir parts records zones p k ws item D Layout Live Seg
(Buff hp H)Low Sz(High hp H))as(New&Protected&Ret).
split;[exact T|exists hp,(Yeak parts p k),(Ys1 b hp dir),(YhcT zones p k),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M&warm&W&Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd&Gap);split;[exact Rd|].
intros c l S;exact(Ret c l(Gap c l S)).
Qed.
End Qcat.

Module Qcau.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qac Qkp QN Qaq Qas Qad Qcj QAJ Qboy Qes Ql7 Qfn Qb6 QfJ Qw7 QGv Qfy QnJ Qn6 QaR Qkj Qar QaA QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yigl(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf
cell dir floor packet stop msg fence first fence0 len0 sources ws item:
Ykq s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YJT s dir ->YaC s ws item ->
Ykq s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0
(fun p k=>sources p k \/YdG(Ydz arr)item p k).
Proof.
intros(Slab&Rt&_&Kai) (w&q&_&_&Cache&Tables)
(hp&parts&records&zones&index&D&N&R&Gap)Live.
destruct(live_cache_unique s w q ws item Cache Live)as(-> & ->).
split;[exact Slab|split].
- pose proof(Yid s bs tx msg fence first _ _ Rt Tables)as Both.
refine(Yej s bs tx msg fence first _ _ Both _).
intros p k[O|[Source|(Seg&_)]].
+left;now left.
+left;now right.
+right;right;now right.
- split;[intros p k a _ _;reflexivity|].
intros top ix Ptr Ready Name b len c k[[Source|(Seg&_)]|Buffer]I.
+exact(Kai top ix Ptr Ready Name b len c k(or_introl Source)I).
+assert(E:ix=index).
{ refine(Ya7 s top hp ix index(YaQ s top ix Ready)
(YaQ s hp index R)_);rewrite N in Name;now injection Name. }
subst ix;destruct(Gap _ _ Live c k(or_intror I)b len Seg)as[L|H];[now right|now left].
+exact(Kai top ix Ptr Ready Name b len c k(or_intror Buffer)I).
Qed.
End Qcau.

Module Qcav.
Import Base Classical.
Import words.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax QJb QJU Qci Qdv QhV QbO Qa2.
 
Definition membc(f:mlstring)(l:list mlstring):=existsb(fun g=>bool_decide(g=f))l.
Lemma Yigm f l:membc f l=true ->In f l.
Proof. unfold membc;intros H;apply existsb_exists in H as(g&I&E);apply bool_decide_spec in E;subst;exact I. Qed.


Theorem Yign mark outside(Closed:forallb(YaG mark outside)(functions guestAst)=true){F} root(start:state 64 F)(C:list funname)p s t:
code start=Yi ->
forallb(fun f=>membc f C)(Qci.callees root)=true ->forallb(fun g=>forallb(fun f=>membc f C)(Qci.callees(bodyof g)))C=true ->
forallb(separated mark outside)(subs root)=true ->forallb(fun g=>forallb(separated mark outside)(subs(bodyof g)))C=true ->
mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros Cst Cr Cc Sr Sc Mark A B.
assert(Croot:forall f,In f(Qci.callees root) ->In f C).
{ intros f I;rewrite forallb_forall in Cr;exact(Yigm _ _(Cr f I)). }
assert(Cclosed:forall g f,In g C ->In f(Qci.callees(bodyof g)) ->In f C).
{ intros g f Ig If;rewrite forallb_forall in Cc;pose proof(Cc g Ig)as H;rewrite forallb_forall in H;exact(Yigm _ _(H f If)). }
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(Ydjr root start C Cst Croot Cclosed a u V)as[L|(g&Ig&Ia)].
- rewrite forallb_forall in Sr;exact(Sr a(Qci.lreach_sub _ _ _ _ L)).
- rewrite forallb_forall in Sc;pose proof(Sc g Ig)as H;rewrite forallb_forall in H;exact(H a Ia). }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Mark;reflexivity).
exact(proj2(Ydb4 mark outside Closed _ _ _ _(YTi mark outside Closed _ _ _ _ Cst All A Live)Mark Cst _ _(YTi mark outside Closed _ _ _ _ Cst All B Live)Mark)).
Qed.
Definition Yigo(p:prog 64):=match p with
|Dec k _(panLang.Load One(Op asm.Add[Var Global g;Const c])) (Seq(Assign Local x _)_)=>
bool_decide(k=strlit "outer")&&bool_decide(g=strlit "ts")&&bool_decide(c=n2w 32)&&bool_decide(x=strlit "cap") |_=>false end.
Definition Yigp f:=negb(existsb(fun n=>bool_decide(f=n))(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx"])).
Definition Yigq:=Eval vm_compute in call_closure 5000[] (Qci.callees Ybo).
Example tail_unique_checks:
forallb(YaG Yigo Yigp)(functions guestAst)=true/\
forallb(fun f=>membc f Yigq)(Qci.callees Ybo)=true/\
forallb(fun g=>forallb(fun f=>membc f Yigq)(Qci.callees(bodyof g)))Yigq=true/\
forallb(separated Yigo Yigp)(subs Ybo)=true/\
forallb(fun g=>forallb(separated Yigo Yigp)(subs(bodyof g)))Yigq=true/\
Yigo Yb3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yigr {F}(en u v:state 64 F):code en=Yi ->
reached Ybo en Yb3 u ->reached Ybo en Yb3 v ->u=v.
Proof.
destruct tail_unique_checks as(Closed&Cr&Cc&Sr&Sc&Mark).
intros Cst A B;exact(Yign Yigo Yigp Closed Ybo en Yigq _ u v Cst Cr Cc Sr Sc Mark A B).
Qed.

Import Qbk QbMl QaT.




 



Import Qco Q5H QgV Qaa Qac QU.
 
End Qcav.

Module Qcaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc86 Qc87 Qdf QBh Qjz Qad Qem Qaq QkI Qez Qty Qd7 Qas Qa5 Qio.
Open Scope N_scope.

Section Joint.
Context {F}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(packet:word 64)(bytes:N)(msg fence first:word 64)(owns:word 64->N->Prop).

Definition Yigs(regions:word 64->N->Prop):=
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>forall p l,regions p l ->Ycw ps rs zs p l).

Lemma Yigt(lefts rights:word 64->N->Prop):
Yigs lefts ->Yigs rights ->Yigs(fun p l=>lefts p l \/rights p l).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &Left) &IX)
(_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yo in A,H;rewrite A in H;now injection H);subst h.
pose proof(Yham s hp dir parts b records t zones y D Dir)as Joint.
pose proof(Yhaj parts b records t zones y)as Both.
assert(Ret:forall p l,Ycw parts records zones p l ->
Ycw(joined_parts parts b)(Yhah records t)(Yhad zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(Yhah records t),(Yhad zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L&M&N0);split;[exact L|split].
+intros ad[R _];exact(M ad R).
+intros ad k p l[R _] [(q&i&Z&U&V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+intros p l[S|S];apply Both;[left;exact(Left p l S)|right;exact(More p l S)].
Qed.

 
Lemma Yigu item(regions:word 64->N->Prop):
Yigs(fun _ _=>False) ->
(forall p l,regions p l ->YZ item p l) ->
(forall p l,regions p l ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>Ycw ps rs zs p l)) ->
Yigs regions.
Proof.
intros Empty Sub Each.
assert(Weaken:forall P Q:word 64->N->Prop,Yigs P ->(forall p l,Q p l ->P p l) ->Yigs Q).
{ intros P Q(T&h&ps&rs&zs&old&fresh&ix&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&R&U& (Heat&More) &IX)Incl.
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l q;exact(More p l(Incl p l q))]|exact IX]. }
assert(One:forall b k,Yigs(fun p l=>regions p l/\(p=b/\l=k))).
{ intros b k;destruct(classic(regions b k))as[In|Out].
- destruct(Each b k In)as(T&h&ps&rs&zs&old&fresh&ix&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&R&U& (Heat&Gap) &IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l(_& -> & ->);exact Gap]|exact IX].
- refine(Weaken _ _ Empty _);intros p l(G& -> & ->);exact(Out G). }
set(a:=table_arrays_at item).
set(cap:=YcZ a).
refine(Weaken _ _(Yigt _ _(One(Yx item)88)
(Yigt _ _(One(array_keys a)((cap+1)*Qas.table_stride item))
(Yigt _ _(One(array_nodes a)((cap+1)*32)) (One(array_order a)((cap+1)*8)))))_).
intros p l R;destruct(Sub p l R)as[A|[A|[A|A]]];auto 6.
Qed.
End Joint.
End Qcaw.

Module Qcax.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qd5 Qac Qad Qae.
Open Scope N_scope.


Import QaR Qad QVM Qn6 QmS QAJ Qc88 Qcaw QBh Qjz Qem Qfn Qar Qas Qkj Qboy QaA QbG.

Lemma Yigv {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->
(forall p k,X p k ->Y7 s bs tx msg fence first(fun b n=>owns b n \/ (b=p/\n=k))) ->
Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt Each.
apply(Yf2g s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I p k c l T Seg.
destruct(Each p k T)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
assert(E1:old=os).
{ apply(Yhp s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yhp s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yhp s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)p k c l(or_intror(conj eq_refl eq_refl))Seg).
- intros b len O.
destruct(Each b len O)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
destruct(Bounds b len(or_intror(conj eq_refl eq_refl)))as(L&K&E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact E.
Qed.

Theorem Yigw {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X item(regions:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Ylu X s dir packet) ->
(forall p k,regions p k ->YZ item p k) ->
(forall p k,regions p k ->Ykq b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p/\l=k)) ->
Y7 s bs tx msg fence first regions/\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Ylu X s dir packet h ps rs zs/\
forall p l,regions p l ->Ycw ps rs zs p l).
Proof.
intros owns Reg Sub Each;split.
- refine(Yej s bs tx msg fence first _ _
(Yigv s bs tx msg fence first owns regions(proj1 Reg)_) (fun p k R=>or_intror R)).
intros p k R;exact(proj1(proj2(Each p k R))).
- apply(Yhan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X regions Reg).
refine(Yigu s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns item regions _ Sub _).
+destruct Reg as(T&h&ps&rs&zs&old&fresh&ix&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&R&U& (Heat&_) &IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p k[]]|exact IX].
+intros p k R;exact(proj1(Each p k R)).
Qed.
End Qcax.

Module QDJ.
Import QSA Qdr QDA QM3 QAb QzO QiC QBE QxF Qg6 Q1x QI1 Qcaj QHo Qir Qah QU Qaq QaM Qcal Qpf QfJ Qbi Qsk.
Import HostMemory.
Import Qag QuM QvW Qd5 QsF Qas Qcak QtW Qq8 Qca7 Qs9 Qac Qw3 QKw.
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
Import QaA QcM Qfn Qw7 QbV QeG Qar QhV Qem QT QbG Qan Qcaq QfH QMg Qcar Qa8 QmF QAJ QcB Qai Qaf QJ Qcd Qb9 Qfy Qcas QGv QnJ Qcat Qcau QLx QpL Qjz Qaa QN QG Qaz Qvo Qkj Qy6 QsX Qco QbO Qad Qcj Qcav Qcax QaR QBh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition prior_account_transport(b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:=
forall p k,w2n buf+64<=w2n p ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k).

Theorem history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop)
(Included:forall p k,original p k ->seed p k)
(HighSubset:forall p k,YdG(Ydz arr)item p k ->reserve p k):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YF2 item original(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbN,b)=(None,final) ->
reached YbN b Yb3 mid ->
let High:=YdG(Ydz arr)item in
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
account_snapshot b mid bs tx/\YkE b mid tx/\
Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\
Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\
(forall a,YQs ws bs a ->memory mid a=memory b a) /\
Yb8(YdG(Ydz arr)item)b mid/\
(forall p k,YdG(Ydz arr)item p k ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p/\l=k)) /\
Y7 mid bs tx msg fence first High/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydm mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0/\Yix tailfin tx hp0 outer sources/\
Yic tailfin hp0 sources(YdB sources) /\
(forall w q,YaC en w q ->Yav(YdB sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yix mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence)
(YdB sources) /\
Ybz mid msg/\
Yic mid hp0 sources(YdB sources) /\
Yic mid hp0 sources X) /\
Yg3 mid ws bs pl(Ydz arr)High item/\
(forall p k,High p k ->YLN buf tx packet p k) /\
Y3V(Ydz arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\
(88<=w2n pl ->(forall p k,High p k ->seed p k) ->
Y3W(Ydz arr)mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands(ReadEntry&ZoneEntry)LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site High.
assert(AtBuild:forall w q,YaC en w q ->YaC b w q).
{ intros w q Q;exact(YqH en b w q Q(f_equal(@Yy HostMemory.HostMemory)Frame)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal(@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:YkB b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Entry as(w&q&Gaps&Placed&Cache&Group).
exists w,q;exact(conj Gaps(conj(Yom en b w bs Frame Placed)(conj(AtBuild w q Cache)
(YuN en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(Yhcb en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(Yiey bs buf item arr ltac:(unfold lo in L;change(w2n YG)with 2701132496 in L;lia)
Order(proj2(Bands ws item LiveEntry)))as Slabs.
destruct(Yigk input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor
D Root(Yn _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before Order(proj1 Ord)L)as(Range&Selected&Words).
assert(C:code en=Yi)by exact(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k(pieces:word 64->N->Prop),
(forall c l,pieces c l ->c=p/\l=k/\w2n buf+64<=w2n c) ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces ->
(account_snapshot b mid bs tx/\YkE b mid tx/\Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\
Tables mid/\forall a,YQs ws bs a ->memory mid a=memory b a) /\
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(window_handoff_interval reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(YQs ws bs)seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Parts c l J)as(-> & -> &_);lia)
(fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm)Seed Run)
as(y&Visit& (((AtMid&SepAt) &Desc&Keep) &Linked&_&Next&Snapshot&StableB&CarryAt&TxAt) &_&EndTail).
assert(y=mid)by exact(Yigr en y mid C(Yn _ _ _ _ _ _ Build Visit)(Yn _ _ _ _ _ _ Build Site)).
subst y;split;[do 9(split;[assumption|]);exact Keep|exact Next]. }
split.
{ intros p k Above Seed;refine(proj2(Walk p k _ _ Seed)).
intros c l(-> & ->);auto. }
assert(One:forall p k(pieces:word 64->N->Prop),
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ ps rs zs=>Ycw ps rs zs p k) ->
(forall c l,pieces c l ->c=p/\l=k/\YdG(Ydz arr)item c l/\w2n buf+64<=w2n c) ->
(account_snapshot b mid bs tx/\YkE b mid tx/\Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\
Tables mid/\forall a,YQs ws bs a ->memory mid a=memory b a) /\
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun _ _=>False)).
{ split;[exact Slab|split].
- refine(Yej b bs tx msg fence first _ _(proj1 Slab)_);intros c l[H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_&hp&ps&rs&zs&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_&Scratch&_).
intros top ix Ptr R N c l d j[Bad|Buf]Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(Ya7 b top hp ix index(YaQ b top ix R)
(YaQ b hp index Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(Yigl b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)
as(_&Rt&_&Apart).
assert(Seed:Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(Yej b bs tx msg fence first _ _ Rt _).
intros c l[O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j[J|Buf]Seg;refine(Apart h r H R Name c l d j _ Seg).
+left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> &_&Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx/\YkE b mid tx/\Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(Yb3,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\
Tables mid/\forall a,YQs ws bs a ->memory mid a=memory b a).
{ destruct Init as(X&_& (R&_) &_).
destruct R as(T&hp&ps&rs&zs&old&fresh&ix&Facts).
refine(proj1(One packet(w2n stop-w2n packet) (fun _ _=>False)_ ltac:(intros c l[]))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&Heat) &_) &IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB&Snapshot&SepAt&Desc&Linked&CarryAt&TxAt&EndTail& (Y&Ext&RegY&WorkY) &Keep).
do 9(split;[assumption|]).
assert(All:forall p k,YdG(Ydz arr)item p k ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)).
{ intros p k J;pose proof(Slabs p k J)as Above.
pose proof(YhcZ b dir ws item Zones Live p k(proj1 J))as Buff.
destruct Init as(X&_& (R&_) &_).
assert(Span:88<=w2n p/\24<=k/\forall h,Yo b h ->w2n p+k<=w2n h).
{ destruct Live as(h&H&_&_&BaseW&_&_&_&Older&Ready).
pose proof(YIt b h item p k(YaQ b h item Ready)(proj1 J))as B.
unfold sourceBase in BaseW;split;[lia|split;[lia|]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia. }
pose proof(Qcat.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns p k ws item
(Yei b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)Layout Live(proj1 J)Span Buff)as S.
refine(proj2(One p k(fun c l=>c=p/\l=k)S _)).
intros c l(-> & ->);auto. }
split.
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- split;[exact All|].
destruct(Yigw b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Y item High
(proj1 RegY) (fun p l Q=>proj1 Q)All)as(Runtime&Together).
split;[exact Runtime|exists Y;refine(conj Ext(conj RegY(conj WorkY _)))].
destruct Iterator as(h0&outer&sources&hp&old&fresh&warm&SeedParts&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Both).
pose proof(fun r I W=>proj2(Both r I W))as Sep.
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep _)))))))).
destruct(Yiej tailfin en b tx packet h0 outer sources Published Frame Dir Rows)as(DirB&RowsB).
pose proof(proj1(proj1 RegY))as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
split;[exact(YLQ b mid tx h0 outer sources DirB Snapshot TsMid)|].
split.
{ pose proof(fun r I W=>proj1(Both r I W))as Above;split;[exact Above|].
assert(Packet:Yl8 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)).
{ destruct Init as(X&_& ((T&h&ps&rs&zs&os&fs&ix&Facts) &_) &_).
exists h,ps,rs,zs,os,fs,ix.
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&_) &_) &IX).
do 17(split;[assumption|]);exact(conj Pkt IX). }
destruct(Yieh tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 sources
SourcePub Look Rows Ptr Sep Above Size FitPacket Packet Limits Warm Frame)as(Inside&Seed).
pose proof SourcePub as((h&_&_&_&H&_&_&_&_&MF&Fst&Limit&_) &_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(window_handoff_sources reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(YQs ws bs)seed(w2n h0-w2n fence) (YdB sources)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Inside c l J);lia)Warm ltac:(lia)Seed Run)
as(y&Visit& (_&_&OrderMid&Next&_) &_).
assert(y=mid)by exact(Yigr en y mid C(Yn _ _ _ _ _ _ Build Visit)(Yn _ _ _ _ _ _ Build Site)).
subst y;refine(conj Next(conj OrderMid _)).
pose proof(proj1(proj2(proj2 Next)))as Saved.
specialize(RowsB ltac:(intros c l J;destruct(Inside c l J);unfold YU;lia)).
split.
- exact(proj2(Yiek b mid tx h0 outer sources _ DirB RowsB Snapshot TsMid(fun _ _ J=>J)Saved)).
- exact(proj2(Yiek b mid tx h0 outer sources Y DirB RowsB Snapshot TsMid
(fun p k Part=>Ext p k(Included p k(proj2(SeedParts p k)(or_intror Part))))Saved)). }
assert(PW:w2n pl+64<=w2n ws).
{ refine(YigY input ctxt s0 fuel lower out pl YbN b ws item D U P Root _ PLName
(Yn _ _ _ _ _ _ Sys Build)Live).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ Sys Build)).
pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct Owner as(w&q&_&Place&Cache&Group).
destruct(live_cache_unique b ws item w q Live Cache)as(-> & ->).
pose proof Group as(_&_&_&_&_&_&_&_&TF&FM&_).
destruct(YiPw b ws item bs arr tx packet ltac:(unfold sourceBase in Msg;unfold lo in L;change(w2n YG)with 2701132496 in L;lia)
Order ltac:(lia)ltac:(lia)Live Place(proj1(Bands ws item LiveEntry)))as(Data&Out).
assert(MidData:Yg3 mid ws bs pl(Ydz arr)High item).
{ refine(YiPx b mid ws bs pl(Ydz arr)High item Live
(YbD _ _ _ _ Site)(Qsk.reached_byte_order _ _ _ _ Site)_ _
(YigZ b ws bs _ pl _ _ item PW Live Data)).
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- intros a A1 A2;exact(Keep a(or_introl(conj A1 A2))). }
assert(Band:forall p k,High p k ->YLN buf tx packet p k).
{ refine(YigR bs arr buf tx packet(Ydz arr)item _(proj1(Bands ws item LiveEntry))Slabs).
unfold lo in L;change(w2n YG)with 2701132496 in L.
rewrite YiPv by lia;lia. }
refine(conj MidData(conj Band _)).
assert(Narrow:Yxj mid dir buf tx High).
{ intros hp1 ix P1 G1 R1 c len S1.
destruct(proj1(proj2 RegY)hp1 ix P1 G1 R1 c len S1)as(A1&B1&C1&D1).
exact(conj A1(conj B1(conj C1(fun p k J=>D1 p k(HighSubset p k J))))). }
pose proof(Yigj b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ydz arr)Y sources item All Narrow
(fun p k J q len S=>Peer ws item LiveEntry q len p k S(proj1 J))Runtime Together)as Ready.
split;[exact Ready|].
intros PlLow SeedHigh.
refine(YigX(Ydz arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
Y sources ws item PlLow _(fun p k J=>Ext p k(SeedHigh p k J))MidData Band Ready).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof(YP _ _ C _ _ Build)as Cb0.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YbN b _ _ Cb0 eq_refl Site)).
exact Name.
Qed.

Definition history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed:word 64->N->Prop) :=
history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed(YdG(Ydz arr)item)seed
(fun _ _ J=>J)(fun _ _ J=>J).
End QDJ.

Module QXi.
Import Q8a.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QbR QeG QY QT Qah QU QZ Qdy QQ Qvw Qai QJ Qac QT8 QN Qaq Qas QG Qkj Qc24 QaD0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qv3 Qc8f QfJ QcM Qw7 QbNV.

Import Qc8M QlG Q8v QwD Qkp.

Definition Yigx(z sys:S)bs(h:word 64) :=
exists bound dir,YhbV z bs dir bound/\w2n bound<=w2n h/\
YdQ sys dir(YPm bound).

Lemma Yigy(s t:S)dir bound:
Yl t=Yl s ->YdQ s dir(YPm bound) ->
YdQ t dir(YPm bound).
Proof.
intros Frame(hp&ps&rs&zs&D&Keep).
exists hp,ps,rs,zs;split;[exact(Yt1 s t hp dir ps rs zs Frame D)|].
change(Yhas(Yl t)hp dir ps rs zs(YPm bound)).
rewrite Frame;exact Keep.
Qed.

 
Definition Yigz(t:S)bs arr:=
exists ws item(z:S)h rows peers oldOwn oldTx(packet:word 64),
YaC t ws item/\
Yhz z h oldOwn bs oldTx arr rows peers/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\
(forall b k,YyV bs item b k ->oldOwn b k) /\
(Yhbe z bs arr/\Yigx z t bs h/\(forall later:word 64,w2n h<=w2n later ->YtA z h bs later rows peers)) /\
(forall hp,Yo t hp ->w2n h<=w2n hp) /\
w2n bs+80<=w2n packet/\memaddrs t=memaddrs z/\be t=be z/\
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a).

Lemma Yih0(s t:S)bs arr:
Yl t=Yl s ->Yigz s bs arr ->Yigz t bs arr.
Proof.
intros Frame(ws&item&z&h&rows&peers&oldOwn&oldTx&packet&
Live&Top&Prefix&Packet&More& (Old& (bound&dir&Front&Small&Reads) &Prior) &Floor&Low&Dom&Byte&Keep).
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:Yigx z t bs h).
{ exists bound,dir;exact(conj Front(conj Small(Yigy s t dir bound Frame Reads))). }
refine(conj _(conj Top(conj Prefix(conj Packet(conj More(conj(conj Old(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- change(YaC(Yl t)ws item);now rewrite Frame.
- intros hp Ptr;apply Floor;change(Yo(Yl t)hp)in Ptr;now rewrite Frame in Ptr.
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)Dom).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Frame)Byte).
- intros a B N;exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Keep a B N)).
Qed.

Theorem Yih1(start s t:S)lower packet hp rv bs arr ws item:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->
Ya s(strlit "out")packet ->Yo s hp ->Ytn hp ->
evaluate(YoH,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n packet ->YaC s ws item ->YaC t ws item ->
(forall dir bound,YdQ s dir(YPm bound) ->
YdQ t dir(YPm bound)) ->
YhcQ s bs arr packet ->Yigz t bs arr.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Low Old New Transfer(w&q&Before&Packet).
destruct(live_cache_unique s ws item w q Old Before)as(-> & ->).
destruct Packet as(z&h&rows&peers&oldOwn&oldTx&Frame&Top&Prefix&Packet&More&Late&Prior).
destruct(YhRQ start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)
as(stop&Ht&Al&Span&Dom&Byte&_&Write).
pose proof(proj1 Top)as Hz.
change(Yo(Yl s)hp)in Ptr;rewrite Frame in Ptr;change(Yo z hp)in Ptr.
unfold Yo in Ptr,Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:Yigx z t bs h).
{ destruct(proj2 Late)as(bound&dir&Front&Limit).
exists bound,dir;exact(conj Front(conj(Limit h Hz)
(Transfer dir bound(Yigy z s dir bound Frame(proj1 Front))))). }
refine(conj New(conj Top(conj Prefix(conj Packet(conj More(conj(conj Late(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- intros x Hx;unfold Yo in Ht,Hx;rewrite Ht in Hx;injection Hx as<-;lia.
- exact(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)).
- exact(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)Frame)).
- intros a B N;exact(eq_trans(Write a B N)(f_equal(fun x=>memory x a)Frame)).
Qed.
End QXi.

Module Qcay.
Import Qboe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpf Qw7 QbR Qxb QU QQ QJ QGO QaR QN Qaq Qas QG Qb69 Qkj Qaxk Qad Qa5 Qae QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yih2 {F}(initial s t:state 64 F)hp buf ret bs cut ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhF true)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->
(forall p k,YdG cut item p k ->YU buf 64 p k) ->
aligned 3 buf ->Ya s(strlit "kb")buf ->
Yg3 s ws bs pl cut X item ->YbU s hp ws item ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
Yau ix=60 ->YaB s hp ix ->
(forall b len,YZ ix b len ->w2n bs<=w2n b/\ YU buf 64 b len) ->
Yav(YZ ix)item ->
evaluate(YhF true,s)=(Some(panSem.Return ret),t) ->
Yg3 t ws bs pl cut X item/\ (forall top,Yo t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T Clear Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88/\len=w2n bs-88) \/YdG cut item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J&_)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_&_&_&_&Start&_&Str&R).
exact(Yha s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YU b n buf 64).
{ intros b n[(-> & ->)|J];[left;change(w2n(n2w 88:word 64))with 88;lia|].
destruct(Clear b n J);[now right|now left]. }
assert(Index:YDR s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J&_)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YDt _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YeO2 hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YeO7 initial(YhF true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Keep).
split.
2:{ intros top Ptr;destruct Final as(q&Q&_&Grow&_).
unfold Yo in Ptr,Q;rewrite Ptr in Q;injection Q as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW&Placed&Slot&Width&Older&Ready&Loc&High).
assert(Dz:Yg3 s ws bs pl cut Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Yh3B s t ws bs pl cut Z item L D Byte Keep Early Dz)
as(_&New&S1&_&_&R1&_).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.

Lemma Yih3 {F}(s t:state 64 F)ws bs pl cut X item buf:
88<=w2n pl ->w2n bs<=w2n buf ->(forall p k,YdG cut item p k ->YU buf 64 p k) ->
Yg3 s ws bs pl cut X item ->Yh3F buf s t ->
Yg3 t ws bs pl cut X item.
Proof.
intros L A B Data(Dom&Byte&Words).
pose proof Data as(_&_&_&_&_&_&_&High).
refine(Ywx t ws bs pl cut(YdG cut item)X item _(fun b len J _=>High b len J)).
refine(Yh3B s t ws bs pl cut _ item L Dom Byte _ _
(Ywx s ws bs pl cut X(YdG cut item)item Data(fun b len J _=>J))).
- intros b len a J C;specialize(B b len J);apply Words;unfold YU in B;unfold YB in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.
End Qcay.

Module Qcaz.
Import Qem.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Ql7 QboY QboG QbnR QboQ QbNV QbR Qar Q1X QbG Qy4 Qjz QiD QVM QaR Qaq Qas Qy6 Qaxk Qad Qa5.
Open Scope N_scope.
Import alignment.

Import QboZ Qw7 Qcak Qcaj Qpf Q8n Qb9 QtW.

Definition Yih4 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item(Y:word 64->N->Prop):=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let both:=fun b len=>owns b len \/Y b len in
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) /\Yau st=60/\
(forall h,Yo s h ->YaB s h st) /\
Ykl pl bs cut item/\Yav(YZ st)item/\
(forall p k,Y p k ->w2n arr+128<=w2n p/\YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k) /\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,Y p k ->Ycw ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->Yav Y ix).

Definition Yih5 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item:=
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(Y76 cut st item).

Theorem Yih6 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n msg+176<=w2n packet ->w2n bs<w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yj8 s bs tx buf arr ->Yh2u s msg ->
Yg3 s ws bs pl cut X item ->
(forall p k,YdG cut item p k ->YLN buf tx packet p k) ->
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
exists st,Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns Fit A B T(Base&_& (Pair&_) &_)Prot Warm
(_&_&_&_&_&_&Loc&_)Band(Peer&Cache&Group).
set(High:=YdG cut item).
assert(Gap:forall h st,Yo s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s h st ->w2n arr+128<=w2n(Yx st) ->Yav(YZ st)item).
{ intros h st Ptr N Ready Low b len p k S J.
destruct(Loc p k J)as[(_&Stop)|Upper].
- pose proof(YQV s h st Ready b len S);right;lia.
- apply(proj1(Peer p k(conj J Upper))b len);right;exists h,st;auto. }
assert(Index:forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->Yav High ix).
{ intros h ix Ptr N Ready p k b len J I.
destruct(proj2(Peer p k J)h ix Ptr N Ready b len I);[now right|now left]. }
destruct Group as(Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat& (_&st&Named&Size&Live&Cover) &Far) &Last).
destruct(Prot h os fs st H Bl Tr(fun q I=>proj1(proj1 G q I))Named Live)as(Low&Away&Buf).
destruct(Warm h st H Named Live)as(Msg&Rows).
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
exists st;refine(conj Named(conj Size(conj _(conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact Live.
- intros p k[J|J].
2:{ destruct(YigS buf tx msg packet p k ltac:(lia)Fit(Band p k J))as(Tx&Message&Buffer&_).
split;[pose proof(proj1(Band p k J));lia|exact(conj Tx(conj Message Buffer))]. }
pose proof(YQV s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+assert(Ext:Y7 s bs tx msg fence first(fun b n=>owns b n \/YZ st b n)).
{ refine(Yf2g s bs tx msg fence first owns(YZ st)Runtime _ _).
*intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold Yo in H,P;rewrite H in P;now injection P);subst hp.
apply YDt;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx(fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L))))Named Live)as(_&Peers&_).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
*intros b len I;destruct Live as(BaseSt&_&Str&C);pose proof(Yha s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;lia]]. }
refine(Yd0 s bs tx msg fence first _ _ _(Yqu s bs tx msg fence first _ High Ext Cache)).
intros b len[I|[I|I]];[left;now left|left;now right|now right].
+exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
*intros p k[J|J];[exact(Cover p k J)|exact(Far p k J)].
*intros q N S p k b len[J|J]I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold YU in*;lia.
Qed.
End Qcaz.

Module Qcb0.
Import Qcaz Qcak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qc88 QOv Qfn QM9 QtW Qboy QIP QAJ.

Import QboQ Qb9 Qcj.

 
Lemma Yih7 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)X sources item st:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
(forall p k,YdG cut item p k ->forall q l,YdB sources q l ->YU q l p k) ->
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Reg&_) (Name&_&Ready&_&Apart&_&Rt&hp&parts&records&zones&old&fresh&index&
H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX)Peer.
split.
- intros p k High;split.
+intros q l[S|(h&r&Ptr&N0&Rd&Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(Ya7 s h h r st(YaQ s h r Rd)
(YaQ s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+exact(Yej s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+apply(Yhan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End Qcb0.

Module Qcb1.
Import Qkj Qcaz QboR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboQ QboN Qbd QboM QRS Qar QY QT Qah QU QbG QZ QCS QQ Qbs Qaq Qas Qnw Qaxi QaQ Qad Qa5.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).

Theorem Yih8 {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(pieces:word 64->N->Prop):
(forall p k,Y76 cut st item p k ->pieces p k) ->mapped s ->
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
Yih4 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces.
Proof.
intros Incl M(Named&Size&Live&Loc&Gap&Order&Both)Early Late Gl Dom Byte Words.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yav pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh2Z s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yo in H;rewrite Gl in H.
destruct(Live h H)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
refine(YfF s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(Incl b len(or_introl J)))as(_&_&_&Of);unfold YU in Of;lia.
Qed.





Lemma Yih9 {F}(s t:state 64 F)(bs cut buf:word 64)item:
w2n bs<=w2n buf ->(forall b len,YZ item b len ->w2n cut+176<=w2n b ->YU buf 64 b len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_words s t bs cut item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a Seg L C;specialize(B b len Seg L);apply Keep;unfold YB in C;unfold YU in B;lia.
- intros h top P Q;unfold Yo in*;rewrite G,P in Q;now injection Q as<-.
Qed.

Theorem YihA {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret(pieces:word 64->N->Prop):
(forall p k,Y76 cut st item p k ->pieces p k) ->mapped s ->
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->
Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->YhY s aw key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Yih4 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces/\
scan_words s t bs cut item/\Yb8 pieces s t.
Proof.
intros Incl M(Named&Size&Live&Loc&Gap&Order&Both)D S I Tk K V Run.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yav pieces).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YeoZ s tx YaF both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh2Y s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
2:{ split;[|intros p k a J C;exact(Keep p k a(or_intror J)C)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(conj Dom(conj Byte(conj _(conj _ _)))).
- intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;do 5 right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(Incl b len(or_intror(conj J H))))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0&_&_&_&Ptr&A&Lim&_).
assert(h0=h)by(unfold Yo in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(YoS s t h ret M P A Lim Run)as(_&u&Pu&_&Grow&_).
unfold Yo in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as<-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h&_&_&_&Ptr&A&Lim&_).
destruct(YoS s t h ret M Ptr A Lim Run)as(_&h0&P&_&Grow&Cap).
assert(h0=top)by(unfold Yo in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YfF s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(Incl b len(or_introl J)))WordAt).
Qed.
End Qcb1.

Module Qcb2.
Import Qkj QboQ Qcaz Qcb1 Qad.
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
Import QaA QcM QboJ Qar QT Qah QU QbG Qbnl QQ QLb Qab Q2b QJ Qac QYf QeH Qaq Qa2 Qm1 QbNK QcL.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QboK QboL Q65 QeG Qbs QZ ProtectedGlobal Qb7G.

Import QboO QboP QboF Qno Qbt Qbd QY Qas QboR QboQ QboS Qxb QiD QaR.
Theorem YihB {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yih4 cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item/\Yb8 pieces s u in
(forall p k,Y76 cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yni s tx addr ->Reserve s ->
reached index_body s Yco y ->Cache y.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yo u h).
{ intros u(_&_&_&_&_&_&_&h&_&_&_&_&_&_&H&_);eauto. }
assert(High:forall b len,YZ item b len ->w2n cut+176<=w2n b ->YU buf 64 b len).
{ destruct R0 as(_&_&_&_&_&Order&_).
intros b len S L;exact(proj2(proj2(proj2(Order b len(Incl b len(or_intror(conj S L))))))). }
assert(C:Cache s).
{ split;[exact R0|split;[|intros p k a J C0;reflexivity];exact(Yih9 s s bs cut buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra&Wa&Ka)G D B W;split.
- exact(Yih8 cut a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl Ma Ra Before After G D B W).
- split.
2:{ intros p k z J C0;rewrite<- (Ka p k z J C0);apply W.
destruct Ra as(_&_&_&_&_&Order&_).
destruct(Order p k J)as(_&_&_&Apart).
unfold YU in Apart;unfold YB in C0;lia. }
exact(scan_words_trans s a b bs cut item(Ptr a Ra)Wa(Yih9 a b bs cut buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh2V s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
assert(Base:forall u,Cache u ->Y7 u bs tx msg fence first owns).
{ intros u((_&_&_&_&_&_&R&_) &_).
exact(Yd0 u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u/\Yni u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh2X s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(Yh1P a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YLk a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh1Q a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YQ _ _ _ _ Ev Ma)(conj Ib
(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YQ _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ en fin bs(Yx q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YQ _ _ _ _ Body Mu)Ez).
destruct(Yh1P x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yx q))by(change(Yj(Yl u)bs 72=Word(Yx q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru&Wu&Ku).
destruct(YihA cut u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yx q)aw addr ret
pieces Incl Mu Ru D Cell Index T K V Body)as(Rz&Wz&Kz).
refine(conj Rz(conj(scan_words_trans s u z bs cut item(Ptr u Ru)Wu Wz)_)).
intros p k a J C0;exact(eq_trans(Kz p k a J C0)(Ku p k a J C0)).
Qed.

Theorem YihC {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yih5 cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item in
mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yni s tx addr ->Reserve s ->
reached index_body s Yco y ->Cache y.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(YihB cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_(fun _ _ J=>J)M Key KB Before After Ix R0 At)as(R&W&_).
exact(conj R W).
Qed.
End Qcb2.

Module Qcb3.
Import Qkj Qcb2 Qcaz Qcb1 Qad.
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
Import QaA QcM QboJ Qar QT Qah QU QbG Qbnl QQ QLb Qab Q2b QJ Qac QYf QeH Qaq Qa2 Qm1 QbNK QcL.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QboK QboL Q65 QeG Qbs QZ ProtectedGlobal Qb7G.

Import QboO QboP QboF Qno Qbt Qbd QY Qas QboR QboQ QboS Qxb QiD QaR.
Theorem YihD {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yih4 cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item/\Yb8 pieces s u in
(forall p k,Y76 cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yni s tx addr ->Reserve s ->
reached index_body s(YhF true)y ->
Cache y \/exists before last v,reached index_body s Yco before/\Cache before/\
evaluate(Yco,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
destruct(Yh2l s y addr(proj1 M)Key At)as(x&L&Cases).
destruct Cases as[E|(en&fin&before&last&rv&v&Entry&Addr&Run&Exit&At0&Ev&E)].
2:{ right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
exact(YihB cut s before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
pieces Incl M Key KB Before After Ix R0 At0). }
left.
pose(P:=fun u:state 64 F=>globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory u a=memory s a).
assert(Py:P y).
{ change(P(Yl y));rewrite E;change(P x).
refine(Yh2X s x buf P M KB _ _ _ L).
- intros a b Frame Pa;change(P(Yl b));rewrite Frame;exact Pa.
- intros p a b Piece Ma K Ev(G&D&B&W).
destruct(YLk a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
refine(conj Loc(conj _(conj(eq_trans Dom D)(conj(eq_trans Byte B)_)))).
+rewrite<- G;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+intros z J;exact(eq_trans(Words z J)(W z J)).
- unfold P;repeat split;intros;reflexivity. }
destruct Py as(G&D&B&W).
split;[exact(Yih8 cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl M R0 Before After G D B W)|].
destruct R0 as(_&_&_&_&_&Order&_).
split.
- refine(Yih9 s y bs cut buf item ltac:(lia)_ G D B W).
intros p k S L0;exact(proj2(proj2(proj2(Order p k(Incl p k(or_intror(conj S L0))))))).
- intros p k z J C;apply W;destruct(Order p k J)as(_&_&_&Apart).
unfold YU in Apart;unfold YB in C;lia.
Qed.

Theorem YihE {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yih5 cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item in
mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yni s tx addr ->Reserve s ->
reached index_body s(YhF true)y ->
Cache y \/exists before last v,reached index_body s Yco before/\Cache before/\
evaluate(Yco,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(YihD cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_(fun _ _ J=>J)M Key KB Before After Ix R0 At)as[(R&W&_)|(u&z&v&A& (R&W&_) &Run&E)].
- left;exact(conj R W).
- right;exists u,z,v;exact(conj A(conj(conj R W)(conj Run E))).
Qed.
End Qcb3.
