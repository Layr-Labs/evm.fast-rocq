From Candidate Require Import ProofBatch0057 ProofBatch0021 ProofBatch0097 ProofBatch0096 ProofBatch0055 ProofBatch0036 ProofBatch0006 ProofBatch0000 ProofBatch0018 ProofBatch0067 ProofBatch0054 ProofBatch0002 ProofBatch0007 ProofBatch0022 ProofBatch0003 ProofBatch0084 ProofBatch0035 ProofBatch0090 ProofBatch0024 ProofBatch0023 ProofBatch0078 ProofBatch0081 ProofBatch0092 ProofBatch0014 ProofBatch0066 ProofBatch0080 ProofBatch0059 ProofBatch0058 ProofBatch0046 ProofBatch0076 ProofBatch0012 ProofBatch0045 ProofBatch0013 ProofBatch0010 ProofBatch0026 ProofBatch0004 ProofBatch0095 ProofBatch0085 ProofBatch0077 ProofBatch0086 ProofBatch0083 ProofBatch0025 ProofBatch0043 ProofBatch0089 ProofBatch0062 ProofBatch0075 ProofBatch0034 ProofBatch0001 ProofBatch0063 ProofBatch0040 ProofBatch0011 ProofBatch0039 ProofBatch0047 ProofBatch0070 ProofBatch0038 ProofBatch0041 ProofBatch0028 ProofBatch0032 ProofBatch0052 ProofBatch0056 ProofBatch0053 ProofBatch0074 ProofBatch0094 ProofBatch0069 ProofBatch0065 ProofBatch0044 ProofBatch0073 ProofBatch0093 ProofBatch0082 ProofBatch0019 ProofBatch0051 ProofBatch0049 ProofBatch0029 ProofBatch0005 ProofBatch0042 ProofBatch0037 ProofBatch0064 ProofBatch0068 ProofBatch0009.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
Module QbcI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QaB QbcG QbZ0 QbcH Qgu QJn QZ QT Qa4 QsU QmM Qb1 Qco Qaa Qap QaO QaK Qcf Qam Qbk QGj Q7k QbEF Qbo Qql QQ Qfx Qka QvD Qac Qbr Qab Qaj Qa5z QpW QN QMy Qkh Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalRefund.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
  Definition Yuw(s t:S):Prop:=YdX s t ev rec/\ Yl t ev 112=Yl s ev 112/\ (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) /\ memaddrs t=memaddrs s/\be t=be s/\ (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Lemma YvR s t u:Yuw s t ->Yuw t u ->Yuw s u.
Proof.
intros((_&O) &A&B&D&E&G&L)((X&O') &A' &B' &D' &E' &G' &L').
exact(conj(conj X(fun a H=>eq_trans(O' a H)(O a H)))(conj(eq_trans A' A) (conj(fun i H=>eq_trans(B' i H)(B i H))(conj(eq_trans D' D)(conj(eq_trans E' E) (conj(fun k H=>eq_trans(G' k H)(G k H))(fun a H=>eq_trans(L' a H)(L a H)))))))).
Qed.
Lemma YHl s t:Yj t=Yj s ->YaE s ev rec ->Yuw s t.
Proof.
intros F Live.
pose proof(f_equal(@memory _ _)F:memory t=memory s)as Mem.
refine(conj(YsT s s t ev rec(f_equal(@Yx _)F)(conj Live(fun _ _=>eq_refl))) (conj _(conj _(conj(f_equal memaddrs F)(conj(f_equal be F)(conj _ _)))))).
- unfold Yl;now rewrite Mem.
- unfold Yl;now rewrite Mem.
- now rewrite(f_equal globals F:globals t=globals s).
- now rewrite Mem.
Qed.
Lemma YgXn stmt s t fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YaE s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->Yuw s t.
Proof.
intros Check M Live Run Flow.
destruct(YkK s ev rec 112 Fr Gap Live eq_refl)as(Cls&_&_&_&_&Apart&_).
destruct(Yt0 stmt s t ev rec fuel r Check M Fr(proj1 Live)Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(YOV s t s ev rec stmt fuel r Check M Fr Gap(conj Live(fun _ _=>eq_refl))Run Flow) (conj(Yf9U stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Cls Run Flow) (conj _(conj D(conj B(conj _ W)))))).
- intros i I;refine(YgXm stmt s t ev rec fuel r Check M Fr Gap Live Run Flow _ _).
left;exists i;split;[lia|reflexivity].
- intros k I;apply K;apply in_or_app;now right.
Qed.
Lemma YgXo(s t:S):globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall x,(forall i,List.In i Ykg ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->YaE s ev rec ->Yuw s t.
Proof.
intros G D B Keep Live.
refine(conj(YfxZ s t s ev rec Fr Gap G Keep(conj Live(fun _ _=>eq_refl))) (conj _(conj _(conj D(conj B(conj _ _)))))).
- unfold Yl;apply Keep;intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia.
- intros i I;unfold Yl;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
cbn[Ykg List.In]in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- now rewrite G.
- intros a H;apply Keep;intros i I;apply Yrv;[exact Fr|cbn[Ykg List.In]in I;lia|lia].
Qed.
Lemma YgXp(s t:S)dst val:YwN Ykg dst val=true ->YaE s ev rec ->evaluate(panLang.Store dst val,s)=(None,t) ->Yuw s t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ s ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgXo s t(proj2(Ybr _ _ _ _ Run))D B(fun addr NotWritten=>proj2(proj2(YbT _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.
Lemma YgXq(s t:S):mapped s ->YaE s ev rec ->evaluate(YqQ,s)=(None,t) ->Yuw s t.
Proof.
intros M Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 3)(YqQ)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YgXo s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
intros addr Free;apply Other;apply Free;cbn[Ykg List.In];auto 8.
Qed.
Lemma YgXr(s t:S)flag:mapped s ->YaE s ev rec ->YgRK s t ev flag ->Yuw s t.
Proof.
intros M Live(_&x&last&cm&depth&Site&Run&End&G&K&_).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:Yuw s x).
{ apply(YgXo s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ Site)| |exact Live].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Ykg List.In]in*;tauto. }
rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&Final).
destruct(YaG YqQ _ _ _ _ eq_refl Final)as(w&Cond&Push).
pose proof(YgXp x u(YfP(strlit "ev")64)(Op asm.Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl(proj1(proj1 Wx))A)as Wu.
pose proof(YgXp u v(YfP(strlit "ev")72)(Op asm.Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A Mx))as Mv.
pose proof(YgXq v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YgXn YLr w last 2 _ reject_push_effect(YI _ _ _ _ Cond Mv) (proj1(proj1 Ww))Push Logic.I)as Wl.
exact(YvR _ _ _(YvR _ _ _(YvR _ _ _ Wx Wu)Wv) (YvR _ _ _ Ww(YvR _ _ _ Wl(YHl last t End(proj1(proj1 Wl)))))).
Qed.
Lemma YgXs(en mid post fin y:S)flag value:mapped en ->YaE en ev rec ->YgRK en mid ev flag ->Yj post=Yj mid ->mapped post ->evaluate(QGj.after_started,post)=(Some(panSem.Return value),fin) ->Yj y=Yj fin ->Yuw en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(YgXr en mid flag M Live Depth)as A.
pose proof(YHl mid post Fp(proj1(proj1 A)))as B.
pose proof(YgXn _ post fin 1 _ started_tail_checked Mp(proj1(proj1 B))Tail Logic.I)as C.
exact(YvR _ _ _(YvR _ _ _ A B)(YvR _ _ _ C(YHl fin y Fy(proj1(proj1 C))))).
Qed.
End LocalRefund.
End QbcI.
Module QbcJ.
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
Import QbcI QbcF QmB QbcC QZ Qag Qea QgH QdX Qh6 Qgp Qvj Qhh QeY QaF Qaa QbQ QfB QbJ QaG QQ Qbu Qab QtD QpW Qnc QN Qih QfP Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YgXt(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo t ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 -> (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YEu bs tx msg fence first s ->YEu bs tx msg fence first t.
Proof.
intros(((B&Xs) &_) & (owns&Rt&_) &_)A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e&r&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
unfold YF in Ev,Et;rewrite Et in Ev;injection Ev as<-.
rewrite Ct in Cur;injection Cur as<-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l&X) &_).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct Rt as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaC s ev rec tail).
{ exact(conj A(conj C(YqU t s ev rec _ _ Spill(proj1(Yra _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:YzI s tail).
{ refine(Yf95 t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h&PH&Bound);exists h;rewrite<-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(YgXi s t ev rec tail root stack bs tx msg fence first Chain N Prev(proj1 Live)Obs _ _ Extra Ptr(YgXh s t tx hp Hp ltac:(lia)Hi Key Dom Be Low)Old).
- intros region R;exact(Yji s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
  Lemma YgXu(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yj z=Yj s ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,u) ->Yj t=Yj u ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo t ->exists ev rec,YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ Yuw ev rec s t.
Proof.
intros M Z Err Call T Post.
pose proof Post as(((B&_) &_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur& (ew&Empty) &_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS t ev rec Live)as Lo.
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact M).
destruct(Yiv z u exn(proj1 Mz)Err Call)as(err&ls&last&v&_&Arg&Body&End).
set(en:=set_locals ls(dec_clock z))in*.
assert(E:Yj en=Yj s)by exact Z.
assert(Fin:Yj t=Yj last)by exact(eq_trans T End).
pose proof(f_equal globals Fin:globals t=globals last)as FT.
pose proof(f_equal globals E:globals en=globals s)as FE.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty"] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Mz)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);rewrite<-FT;exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);now rewrite<-FT).
assert(Em:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);now rewrite<-FT).
destruct(Yvn en last ev rec err v Mz Em A Fr C Lo Gap Arg Body)as(Keys&Words).
destruct(Ypr en last ev rec err v[]eq_refl Mz Em A C Fr Gap Arg Body)as(_&Away).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Dom:memaddrs t=memaddrs s)by(now rewrite(f_equal(@memaddrs _ _)Fin:memaddrs t=memaddrs last),D,(f_equal(@memaddrs _ _)E:memaddrs en=memaddrs s)).
assert(Be:be t=be s)by(now rewrite(f_equal(@be _ _)Fin:be t=be last),Byte,(f_equal(@be _ _)E:be en=be s)).
assert(Glob:forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite FT,<-FE;exact(Keys k I). }
assert(Low:forall a,w2n a<scratchStart ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Words. }
assert(High:forall a,Yfq ev rec a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Away. }
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Obs:Yeu s t ev rec).
{ intros a(Watch&Done);apply High;split;[|exact Done].
intros i I;apply YWr;[exact(YdzQ ev rec a Gap Watch)| |].
- change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;lia. }
unfold YF in A;rewrite FE in A,C.
exists ev,rec;refine(conj A(conj C(conj(conj Live Obs)(conj _(conj _(conj Dom(conj Be(conj Glob _)))))))).
3:{ intros a B;apply Low;lia. }
2:{ intros i I;exact(High _(proj2(Yz5 ev rec i Fr Gap I))). }
- unfold Yl;apply High;split.
+intros i I Eq;apply YdI in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgXv(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo t ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yuw ev rec s t ->YEu bs tx msg fence first s ->YEu bs tx msg fence first t.
Proof.
intros Post A C((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(YgXt start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.
Lemma YgXw(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yj z=Yj s ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,u) ->Yj t=Yj u ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo t ->YEu bs tx msg fence first s ->YEu bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(YgXu start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo M Z Err Call T Post)as(ev&rec&A&C&W).
exact(YgXv start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
End QbcJ.
Module QbcK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeS QZ QU QEt QjM QlI QN.
Open Scope N_scope.
Definition YgXx {F}(en:state 64 F)ev pm:Prop:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/Yl en pm 32=panSem.Word recipient).
Lemma YgXy {F}(s:state 64 F)op ev pm vs p ls rt: (op=244 \/op=250) ->Ya s(strlit "msg")pm -> (op=250 ->Ya s(strlit "to")(ev+n2w 240)%w) ->extra.OPT_MMAP(eval s)(fst(Yls(YpE op)))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->YgXx(set_locals ls(dec_clock s))ev pm.
Proof.
intros Op PM To Eval L.
assert(Fourth:List.nth_error(fst(Yls(YpE op)))4=Some(if op=?244 then panLang.Load One(increment(strlit "msg")(n2w 32))else Var Local(strlit "to")))by(destruct Op as[->| ->];reflexivity).
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdEG in Types.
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
destruct(QeS.mmap_nth _ _ _ _ _ Eval Fourth)as(rv& [= <-] &Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn[eval]in Value;rewrite(Ybj _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(Ya s(strlit "to")recipient)in Value.
unfold Ya in*;rewrite To in Value;now injection Value.
Qed.
End QbcK.
Module QbcL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOl QZ Q6Z QT QU Qmv Qaa Qap QaG Qft QaM QQ QjM QQR Qbr Qon QlI QN Qc9 Qjf QCO Qpo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgXz {F} ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->caller_path YgI tgt u p s ->mapped s ->YH ev ->YF s ev -> (bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path YgI tgt u tail z/\mapped z/\YF z ev/\ (forall a,Yfyv ev a ->memory z a=memory s a) /\ (scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(Ytk f)as[cost|]eqn:Price;[|discriminate Cut];assert(Off:YgI(DecCall key sh f args q)=false)by(cbn[YgI];destruct(bool_decide(f=strlit "generic_call"))eqn:Bad;[|reflexivity];apply bool_decide_spec in Bad;rewrite Bad in Price;discriminate Price);destruct(Yb5a _ _ _ _ _ _ _ _ _ Off Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:Yzo s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(Yfyw s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdEU name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdET name bound key f)Cut Next(YI _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _)))); [intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
Definition YgY0 op:=match YpE op with Dec _ _ _ q=>q|p=>p end.
Lemma YgY1 op:(op=244 \/op=250) ->paid_chain 7(Yh(Yax op))=Some(YpE op) /\ YpE op=Dec(strlit "msg")One(Yhb 112)(YgY0 op) /\ spine_keeps(strlit "msg")YgI(YgY0 op)=true/\ (op=250 ->scanned_to(strlit "to")7(Yh(Yax op))false=true/\ spine_keeps(strlit "to")YgI(YgY0 op)=true).
Proof. intros[->| ->];vm_compute;repeat split;intros;try reflexivity;discriminate. Qed.
Lemma YgY2 ev:YH ev ->Yfyv ev(ev+n2w 112)%w.
Proof.
intros(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia.
- left;rewrite Yq by lia;lia.
Qed.
Lemma YgY3 {F}(h u:state 64 F)ev op tgt: (op=244 \/op=250) ->mapped h ->YH ev ->YF h ev ->caller_path YgI tgt u(Yh(Yax op))h ->exists pm,Yl h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\ (op=250 ->Ya u(strlit "to")(ev+n2w 240)%w).
Proof.
intros Op M Fr Ev Path.
destruct(YgY1 op Op)as(Cut&Sh&KeepMsg&Scan).
destruct(YgXz ev(strlit "to")tgt u 7 _ _ h false Cut Path M Fr Ev ltac:(discriminate))as(z&Here&Mz&Ez&Keep&Mask).
rewrite Sh in Here.
destruct(YYu _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yl h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yl z ev 112=panSem.Word pm)by(unfold Yl;rewrite Keep by exact(YgY2 ev Fr);exact Ptr).
rewrite(Yfl z ev 112 pm Ez(Ycr z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
exists pm;split;[reflexivity|split].
- unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest KeepMsg);apply YfQc.
- intro Static;destruct(Scan Static)as(Test&Kept).
unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest Kept).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Mask Test).
Qed.
End QbcL.
Module QbcM.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbcK QbcL QcA QAQ Qji QZ QT QU Qap QaG QEt Qft QGj QaM QQ QjM Qax Qac Qay Qq8 QJ Qab Qaj QlI Qa5 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Theorem YgY4 {F} op(p:prog 64)(s t:state 64 F)ret:p=Yh(Yax op) ->(op=244 \/op=250) ->fst(Yls p)=fst(Yls(YpE op)) ->prefix_target YgI[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls p))after_started) ->mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre en mid flag post fin,evaluate(Ydu p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\ (forall ev,YH ev ->YF s ev ->exists pm,Yl s ev 112=panSem.Word pm/\YgXx en ev pm) /\ Ymc en/\ (flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ Yj post=Yj mid/\mapped post/\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros Decl Kind Actual Cut M Run.
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yj t=Yj fin).
{ destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[|split;[exact Q|split]]]]]].
- intros ev Fr Active.
rewrite Decl in Path.
destruct(YgY3 s site ev op _ Kind M Fr Active Path)as(pm&Slot&Key&To).
exists pm;split;[exact Slot|].
rewrite Actual in Args;rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
exact(YgXy site op ev pm vs _ ls rt Kind Key To Args Look).
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
End QbcM.
Module QbcN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcI QbZ5 QZ QmC QsU QC7 Qb1 Qaa Qap Qam Qbk Q7k QbEF Qql QQ Qf2 QvD Qac QN Qlk QbEK Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Raised.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YgY5(s t:S)err:mapped s ->YaE s ev rec ->evaluate(YTn,s)=(Some(Exception evm_tag err),t) ->Yuw ev rec s t.
Proof.
intros M Live Run;rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t err(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t err(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(YgXp ev rec Fr Gap s u(YfP(strlit "ev")64)(Op asm.Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Live A)as Wu.
pose proof(YgXp ev rec Fr Gap u v(YfP(strlit "ev")72)(Op asm.Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YgXq ev rec Fr Gap v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YgXn ev rec Fr Gap YLr w t 2 _ reject_push_effect(YI _ _ _ _ Cond Mv) (proj1(proj1 Ww))Push eq_refl)as Wl.
exact(YvR ev rec _ _ _(YvR ev rec _ _ _ Wu Wv)(YvR ev rec _ _ _ Ww Wl)).
Qed.
Lemma YgY6(s t:S)err:mapped s ->YZ s ->YaE s ev rec ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->Yuw ev rec s t.
Proof.
intros M Ga Live Run.
pose proof Live as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Wu:Yuw ev rec s u).
{ apply(YgXo ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ At)| |exact Live].
intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Ykg List.In]in*;tauto. }
enough(W:Yuw ev rec u last).
{ exact(YvR ev rec _ _ _ Wu(YvR ev rec _ _ _ W(YHl ev rec last t End(proj1(proj1 W))))). }
destruct Cases as[->| ->];[exact(YgY5 u last err Mu(proj1(proj1 Wu))Branch)|].
assert(Gu:YZ u)by(unfold YZ,YaH in*;rewrite Gl;exact Ga).
pose proof(proj1(proj1 Wu))as Sx.
assert(Ar:child_arena u rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) & (b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgRU u last rec err Mu Gu Ar Branch)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom&_&Be&_).
refine(conj(Yfxl u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch) (conj _(conj _(conj Dom(conj Be(conj _ _)))))).
- unfold Yl;apply Words;right;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold Yl;apply Words;right;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros a H;apply Words;left;lia.
Qed.
End Raised.
End QbcN.
Module QbcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcM QbcK QbcN Qar QaF QEu QbcD QbcJ QbcF QbcI QbXa QmB QbX9 QbZ0 Qb2 QZ QT Qb1 Qap Qbk QaG Qft QGj QbEJ QaM QQ QjM Qbc Qac Qhb Qq8 QJ Qab Qaj QlI QN Qlk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgY7 bs tx msg fence first(s:S):Prop:=YEu bs tx msg fence first s/\ exists ev rec,YH ev/\w2n rec+104<=w2n ev/\YaE s ev rec.
Lemma YgY8 bs tx msg fence first(s t:S):Yx s=Yx t ->memaddrs t=memaddrs s ->be t=be s ->YgY7 bs tx msg fence first s ->YgY7 bs tx msg fence first t.
Proof.
intros Eq D B(Old&e&r&Fr&Gap&Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
destruct Old as(Loc&Marks&Saved&Links).
refine(conj _(conj(YgNJ s t tx(eq_sym Eq)D B Marks)(conj _ _))).
+intros ev A;unfold YF in A;rewrite Gl in A.
unfold Yz8,Yl;rewrite Mem;exact(Loc ev A).
+intros rec p(ev&top&tail& (A&C&Ch) &Edge).
rewrite Gl in A,C.
pose proof(Yhj t s _ _ _(eq_sym Mem)Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj(conj A(conj C Sp))Edge)))))as((L&Out&Res) &Target).
split;[|unfold Yz8,Yl;rewrite Mem;exact Target].
split;[exact(YoC s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold Yl;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above&owns&Rt&O).
exact(conj Above(ex_intro _ owns(conj(YR3 s t _ _ _ _ _ _ Rt(eq_sym Eq)D B)O))).
+intros ev top tail(A&C&Ch);rewrite Gl in A,C.
unfold creation_pairs,Yl;rewrite Mem.
exact(Links ev top tail(conj A(conj C(Yhj t s _ _ _(eq_sym Mem)Ch)))).
- exists e,r;exact(conj Fr(conj Gap(YeG s t e r(eq_sym Eq)Stack))).
Qed.
  Definition YgY9 bs tx msg fence first(h y:S)op:Prop:=let body:=Yh(Yax op)in exists pre en mid flag,evaluate(Ydu body,h)=(None,pre) /\ Yx pre=Yx en/\reached body h Ybn en/\ evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\ (forall ev,YH ev ->YF h ev ->exists pm,Yl h ev 112=panSem.Word pm/\YgXx en ev pm) /\ Ymc en/\ (~YgY7 bs tx msg fence first pre \/ (flag=ValWord(n2w 1) /\Yj y=Yj mid/\YgY7 bs tx msg fence first en/\ ~YEu bs tx msg fence first mid)).
Lemma YgYA(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) ->Yj y=Yj t ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> ~YEu bs tx msg fence first y ->YgY9 bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Yls body)=fst(Yls(YpE op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))QGj.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgY4 op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(YgY7 bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(YgY8 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbk.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(YgXg bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgRL en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
destruct(YgXs ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))as((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(YgXt start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.
Definition YgYB bs tx msg fence first(h t:S)op exn:Prop:=let body:=Yh(Yax op)in let err:=Some(Exception(strlit "EvmErr")exn)in(evaluate(Ydu body,h)=(err,t) /\~YgY7 bs tx msg fence first t) \/exists pre en mid,evaluate(Ydu body,h)=(None,pre) /\ Yx pre=Yx en/\reached body h Ybn en/\ Ymc en/\evaluate(Ybn,en)=(err,mid) /\ Yj t=Yj mid/\~YgY7 bs tx msg fence first pre.
Lemma YgYC(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) -> (forall en,reached(Yh(Yax op))h Ybn en ->YZ en) ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,u) ->Yj y=Yj u ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> ~YEu bs tx msg fence first y ->YgYB bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(YI _ _ _ _ Run M)as Mt.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Yls body)=fst(Yls(YpE op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))QGj.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfRU op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
intros(Old&_);apply Bad.
exact(YgXw start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(YgY8 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbk.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgY6 ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YHl ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgXu start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(e&r&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YF in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
apply Bad;exact(YgXv start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C(YvR ev rec _ _ _ W(YvR ev rec _ _ _ Wt Wy))Old).
Qed.
End QbcO.
Module QbcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbbl QT QU QbFX QaF FrameIterationWork QbS Qam Qft QbFU QQ Qbc Qay Qb4 QJ Qab Qgz QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YzT(s y:S)(Q:N->S->S->option(result 64)->Prop):Prop:=exists pc(b:word 8)h t r,let en:=Ybp(YaZ s)pc in let op:=w2n b in let body:=Yh(Yax op)in eval s(Ybc(strlit "ev")0)=Some pc/\ eval en Yar=Some(ValWord(w2w b)) /\ ~Ye6 en b/\ ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) /\ reached YR s Yz en/\reached Yz en body h/\ Yj h=Yj s/\evaluate(body,h)=(r,t) /\Q op h t r/\ ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(Yxl,z)=(None,u) /\Yj y=Yj u)).
Lemma YgYD(x y:S):mapped x ->YXH x y ->YzT x y(fun _ _ _ _=>True).
Proof.
intros M(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End).
set(s:=Ybp(YaZ x)pc)in*.
set(op:=w2n b)in*.
change(mapped s)in M.
assert(K:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by tauto.
destruct(Yaz YA Yz s)as(j&W).
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYf _ s _ z op rv C Cen Hop DL Run)|exact(YfYN _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exists pc,b,h,t,(Some(panSem.Return v)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
left;exists v;split;[reflexivity|now rewrite End].
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYg _ s _ z op exn C Cen Hop DL Run)|exact(YfYO _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
exists pc,b,h,t,(Some(Exception(strlit "EvmErr")exn)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.
Import QbcF QbcJ QmB.
Import QbcO Qlk Qar QY.
Definition YgYE bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=let P:=YEu bs tx msg fence first in P h/\~P t/\ ((op=244 \/op=250) -> (exists value,r=Some(panSem.Return value) /\YgY9 bs tx msg fence first h y op) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn) /\YgYB bs tx msg fence first h t op exn)).
Lemma YgYF(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped x ->YXH x y ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR x Ybn en ->YZ en) ->let P:=YEu bs tx msg fence first in P x ->~P y ->YzT x y(YgYE bs tx msg fence first y).
Proof.
intros M Launch Post Arena P Good Bad.
destruct(YgYD x y M Launch)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr&_&Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(YgXg bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v&_&Fin)|(exn&z&u&_&Z&Err&Catch&Fin)].
- exact(YgXg bs tx msg fence first t y Fin Ok).
- exact(YgXw start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo(YI _ _ _ _ Hr Mh)Z Err Catch Fin Post Ok). }
split;[exact Lost|intro Op].
destruct Suffix as[(v& -> &Fin)|(exn&z&u& -> &Z&Err&Catch&Fin)].
- left;exists v;split;[reflexivity|].
exact(YgYA start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr Fin Post Bad).
- right;exists exn;split;[reflexivity|].
exact(YgYC start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr(fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Bad).
Qed.
End QbcP.
Module QbcQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qap QaG QaM QQ QQR Qon QN QCO Qpo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbOl.
Fixpoint chain_clear(mark:prog 64->bool) (n:nat)(p:prog 64):bool:=match n,p with|O,_=>true|S k,DecCall _ _ _ _ q=>negb(mark p)&&chain_clear mark k q|_,_=>false end.
Lemma YgYG {F} mark ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->chain_clear mark n p=true ->caller_path mark tgt u p s ->mapped s ->YH ev ->YF s ev -> (bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path mark tgt u tail z/\mapped z/\YF z ev/\ (forall a,Yfyv ev a ->memory z a=memory s a) /\ (scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Clean Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
cbn[chain_clear]in Clean;apply andb_true_iff in Clean as[Off Clean];apply negb_true_iff in Off.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(Ytk f)as[cost|]eqn:Price;[|discriminate Cut];destruct(Yb5a _ _ _ _ _ _ _ _ _ Off Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:Yzo s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(Yfyw s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdEU name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdET name bound key f)Cut Clean Next(YI _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _)))); [intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
End QbcQ.
Module QbcR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOl Q3c QZ Q6Z QT QU Qmv Qap QaG QaM QQ Qbr QN Qc9 Qjf QCO QbcQ QKv QuM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgYH op:=match YNS op with Dec _ _ _ q=>q|p=>p end.
Definition YgYI op:=match YgYH op with Dec _ _ _ q=>q|p=>p end.
Lemma sender_scan op:(op=241 \/op=242) ->chain_clear sender_site 8(YeM op)=true/\ paid_chain 8(YeM op)=Some(YNS op) /\ scanned_to(YhS op)8(YeM op)false=true/\ YNS op=Dec(strlit "msg")One(Yhb 112)(YgYH op) /\ spine_keeps(strlit "msg")sender_site(YgYH op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.
Lemma YgYJ:spine_keeps(strlit "to")sender_site(YgYH 241)=true/\ YgYH 242=Dec(strlit "to")One YVL(YgYI 242) /\ spine_keeps(strlit "to")sender_site(YgYI 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbOm.
Definition YgYK {F}(h u:state 64 F)ev(op:N):Prop:=exists pm to,Yl h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\ Ya u(strlit "to")to/\ (op=241 \/(Yfyv ev(pm+n2w 32)%w ->Yl h pm 32=panSem.Word to)).
Theorem YgYL {F}(h u:state 64 F)ev op tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path sender_site tgt u(YeM op)h ->YgYK h u ev op.
Proof.
intros Op M Fr Ev Path.
destruct(sender_scan op Op)as(Clean&Cut&Scan&Sh&KeepMsg).
destruct(YgYG sender_site ev(YhS op)tgt u 8 _ _ h false Cut Clean Path M Fr Ev ltac:(discriminate))as(z&Here&Mz&Ez&Keep&Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YYu _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yl h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yl z ev 112=panSem.Word pm)by(unfold Yl;rewrite Keep by exact(Yfz3 ev Fr);exact Ptr).
rewrite(Yfl z ev 112 pm Ez(Ycr z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest KeepMsg);apply YfQc).
destruct YgYJ as(KeepCall&Code&KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YYu _ _ _ _ _ _ _ _ Rest eq_refl)as(rv&ReadTo&Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in*.
assert(Key:Ya x(strlit "msg")pm)by apply YfQc.
unfold YVL in ReadTo;cbn[eval]in ReadTo;rewrite(Ybj _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as<-.
destruct(Yl z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Tail KeepCode),YfQc.
change(Some(Val(Yl z pm 32))=Some(ValWord to));now rewrite At.
+intro Safe;unfold Yl in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbcR.
Module QEF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Qfa Qbf Qg0 Q7y QCm QMm QbcH QL7 QbYx QBV QZ QT QrZ QdX Qco Qaa Qap QaK Qcf QaG QbD Qfp Qbo QtB Qql QAB QQ QjM Qf2 Qfx Qac Qaq QJ QbK Qaj Qbv Qmx QlI QN Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Definition record_words(b t:state 64 F) (ptr:word 64):Prop:=forall i,i<=96 ->Yl t ptr i=Yl b ptr i.
Lemma record_low i:i<=96 ->w2n(rec+n2w i)%w+8<=w2n ev.
Proof. intros Small;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. Qed.
Lemma record_store(x z:state 64 F)dst val r:YwN[72;184]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->record_words x z rec.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
intros j J;unfold Yl;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
intro Eq;pose proof(record_low j J)as L;rewrite Eq,Off in L by(cbn in In;lia);lia.
Qed.
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Lemma record_step(e y:state 64 F)f0 r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YcR(Ydu(Yh f0))e Inv site f args) ->Inv e ->evaluate(Ydu(Yh f0),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers Ie Run Flow.
assert(Check:Yjk Yns(effect_function YsO 5)(Ydu(Yh f0))=true)by(destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlR x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXI o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Yp3;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(YCA _ e Inv T0 _(Yqm _ _ Inv T0 YsO _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcN f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgXl _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite<- (W i I);unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(record_low i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMe o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Wr Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix&W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfxg x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
End Prefix.
End QEF.
Module QSr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Qfa Qbf Qg0 Q7y QCm QbYy QMm QEF QbcH QbZK QKv QL7 QbYx QzG QBV QZ QT QrZ QdX Qco Qaa Qap Qcf Qbl QbD Qfp QV1 QCM Qbo QtB Qql QAB QQ QjM Qf2 Qfx Qac Q3r Qaq QJ QbK Qaj Qbv Qmx QN Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem YgYM(e y:state 64 F)stmt bnd extra special r:Yjk special(effect_function bnd 5)stmt=true -> (forall f,bnd f=true ->YsO f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydz Yh4 f=true \/extra f=true) ->YJ site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yns q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yez stmt e Inv q) ->Inv e ->evaluate(stmt,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlR x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXI o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Yp3;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(YCA _ e Inv T0 _(Yqm _ _ Inv T0 bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcN f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgXl _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite<- (W i I);unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(record_low ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMe o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Yns q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&W0);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfxg x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Theorem YgYN(e y:state 64 F)stmt bnd extra special r:Yjk special(effect_function bnd 5)stmt=true -> (forall f,bnd f=true ->YsO f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,(Ydz Yh4 f=true \/extra f=true) ->YJ site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yns q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yez stmt e Inv q) ->Inv e ->evaluate(stmt,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check Class M Writers.
exact(YgYM e y stmt bnd extra special r Check Class M(fun site f args _=>Writers site f args)).
Qed.
Theorem YgYO(e y:state 64 F)f0 r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb8(Yh f0))e Inv site f args) ->Inv e ->evaluate(before_mark Yb8(Yh f0),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgYN e y _ YgSN extra YgSM r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold YgSN in B;apply andb_true_iff in B as[B Ne].
unfold YEm,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHt(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yl;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End QSr.
Module QBv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbYy QEF QbcH QL7 QbYx QT QdX Qap Qcf Qbl QbD Qfp QtB QjM QJ QN Qar QSr Q6b QbFW QbFY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Definition YgYP(second:bool)f:=if second then YfYi f else YfYY f||bool_decide(f=strlit "get_account").
Definition creation_writers(second:bool)f:=bool_decide(f=strlit "extend_memory") ||YgYP second f.
Definition creation_prefix(second:bool):=before_mark YjM(Yh(if second then guestFn_op_create2 else guestFn_op_create)).
Definition creation_boundary second f:= (YsO f&&negb(Ydz Yh4 f)) ||YfYX f||creation_writers second f.
End Prefix.
End QBv.
Module QbcS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX6 QZ QT QU Qap QaG QmG QaM QQ Qbc QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbX7 QbcR QuM QKv Q3c Qaq Qac QWA QJ.
Import extra.
Fixpoint binding_args(mark:prog 64->bool) (q:prog 64):option(list(exp 64)):=if mark q then match q with DecCall _ _ _ args _=>Some args|_=>None end else match q with|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>binding_args mark b|_=>None end.
Lemma YgYQ {F} mark site(x h:state 64 F)q:caller_path mark site x q h ->binding_args mark q=binding_args mark site.
Proof.
intros Path;induction Path;[reflexivity|..];cbn[binding_args];rewrite H;assumption.
Qed.
Lemma YgYR op(h x:S)ev bs site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key).
pose proof(binding_spine_path sender_site YgSL sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgYL h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeM op)=Some args).
{ rewrite(YgYQ _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVL]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVL in Av;cbn[eval]in Av;rewrite(Ybj _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yl in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QbcS.
Module QbcT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX6 QT Qap QaM Qbc QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbX7 Q3c QWA QJ.
Import extra.
Import QBv QbcS Qjf Qcf QbST Qav.
Definition account_mark(q:prog 64):bool:=match q with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Definition YgYS:=Eval vm_compute in grow_bad account_mark[]20.
Definition YgYT f:=negb(Ydz YgYS f).
Example YQl:forallb(YaD account_mark YgYT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint preceding(q:prog 64):option(prog 64):=if account_mark q then None else match q with|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>if account_mark b then Some q else preceding b|_=>None end.
Definition account_site:=match preceding(creation_prefix false)with|Some(Dec _ _ _ b)=>b|_=>panLang.Skip end.
Lemma YgYU:checked_binding_spine account_mark YgYT(creation_prefix false)=true/\ preceding(creation_prefix false)=Some(Dec(strlit "msg")One(Yhb 112)account_site) /\ account_mark account_site=true/\binding_args account_mark(creation_prefix false)=Some[YVL].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbcT.
Module QbcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcT Qji Qkq Qbl QaM QQ Qbc QJ Qab Qmx QN Qaeh QSe.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition size_test:=match Yby with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition size_guard:=If size_test(Raise(strlit "EvmErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition YgYV:=match before_mark account_mark Yby with Seq _ b=>b|_=>panLang.Skip end.
Definition sender_site:=match prefix_target account_mark[]Yby with Some q=>q|_=>panLang.Skip end.
Lemma YgYW:prefix_target account_mark[]Yby=Some sender_site/\ before_mark account_mark Yby=Seq size_guard YgYV.
Proof. split;reflexivity. Qed.
Lemma YgYX(s t:S)ex:code s=Yi ->evaluate(before_mark account_mark Yby,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yj t=Yj s.
Proof.
intros C Run;rewrite(proj2 YgYW),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(size_guard,s))as[[o|]u]eqn:Guard.
2:{ pose proof(YdIM _ _ _ _ _ Guard)as ->.
exact(False_rect _(YBJ _(@Yn9 HostMemory.HostMemory 8)YgYV ltac:(vm_compute;reflexivity)s t ex C Run)). }
injection Run as -> ->.
unfold size_guard in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s size_test)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;try discriminate Guard.
destruct(FLOOKUP _ _)in Guard;try discriminate Guard.
cbn[eval]in Guard;destruct(andb _ _)in Guard;try discriminate Guard;injection Guard as<- <-;reflexivity.
Qed.
Definition YgYY(en mid:S)r:Prop:=exists x last,caller_path account_mark sender_site x Yby en/\ reached Yby en sender_site x/\evaluate(sender_site,x)=(r,last) /\Yj mid=Yj last.
Lemma YgYZ(en mid:S)r:mapped en ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(Yby,en)=(r,mid) -> (Yj mid=Yj en/\exists ex,r=Some(Exception(strlit "EvmErr")ex)) \/YgYY en mid r.
Proof.
intros M Shape Run.
enough((exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark account_mark Yby,en)=(r,mid)) \/exists x last,caller_path account_mark sender_site x Yby en/\ reached Yby en sender_site x/\evaluate(sender_site,x)=(r,last))as[(ex& -> &Early)|(x&last&Path&Site&Bind)].
- left;split;[exact(YgYX _ _ _(proj1 M)Early)|now exists ex].
- right;exists x,last;destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit).
rewrite Run in Back;injection Back as<-;auto.
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(Yhh _ _ _ _(proj1 YgYW)_ _ _ _ _(reached_root _ en)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDG _ _ _(proj1 YgYW)_ _ _ _ _ _(reached_root _ en)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End QbcU.
Module QbcV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Import Qmt QF7 QXI.
Definition YJJ:=match YxR with Seq _ q=>q|_=>panLang.Skip end.
Example create_success_structure:YxR=Seq Ydt YJJ.
Proof. reflexivity. Qed.
End QbcV.
Module QbcW.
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
Import extra.
Import QT QpT QU Q4s QDD QaG QaY QQ Qab Qmx QN QbcV QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition push_address:=discard "stack_push"[Var Local(strlit "av")].
Definition address_tail:=DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "address_to_u256") [Var Local(strlit "contract_address")]push_address.
Lemma YgYa {F}(s t:state 64 F)r:code s=Yi ->evaluate(address_tail,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists x z,memory x=memory s/\globals x=globals s/\memaddrs x=memaddrs s/\be x=be s/\code x=code s/\evaluate(push_address,x)=(r,z) /\Yj t=Yj z.
Proof.
intros C E Flow;unfold address_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try solve[injection E as<- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;try solve[injection E as<- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct Flow as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|].
1-4,7-8:injection E as<- <-;destruct Flow as[Bad|[w Bad]];discriminate.
- destruct(_&&_)%bool in E;[|injection E as<- <-;destruct Flow as[Bad|[w Bad]];discriminate].
destruct(evaluate(push_address,_))as[o z]eqn:Z in E;injection E as<- <-.
destruct(Yg6d s u[Var Local(strlit "contract_address")]b ls rt v C ltac:(exists vs;auto)B)as(M&G).
destruct(evaluate_invariants _ _ _ _ B)as(D&_&By&_).
eexists;exists z;refine(conj _(conj _(conj _(conj _(conj _(conj Z eq_refl)))))).
all:first[exact M|exact G|exact D|exact By|exact(evaluate_code_invariant _ _ _ _ B)].
- injection E as<- <-;destruct Flow as[Bad|(w&Eq)];[discriminate|injection Eq as -> ->].
rewrite C in L;exfalso.
exact(Yn9 6(strlit "address_to_u256")ltac:(vm_compute;reflexivity)vs b ls rt L(set_locals ls(dec_clock s))u w C B).
Qed.
Lemma YgYb {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Yg6Y,s)=(None,t) ->globals t=globals s/\forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C Ev Empty Run;rewrite creation_set_retdata_shape in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&out&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "empty"))as[ptr|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(Y9C entry z ev empty out)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
Lemma YgYc {F}(s t:state 64 F)r ev empty:code s=Yi ->YF s ev ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YJJ,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->mapped s ->exists x z,mapped x/\globals x=globals s/\memaddrs x=memaddrs s/\be x=be s/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory s a) /\ evaluate(push_address,x)=(r,z) /\Yj t=Yj z.
Proof.
intros C Ev Emp Run Flow.
change(evaluate(Seq Yg6Y address_tail,s)=(r,t))in Run.
destruct(Yqn Yg6Y address_tail s t r ltac:(apply(YBJ _(@Yn9 F 16));vm_compute;reflexivity)C Run Flow)as(y&Clear&Tail).
destruct(YgYb s y ev empty C Ev Emp Clear)as(G&W).
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_).
destruct(YgYa y t r(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)Tail Flow)as(x&z&Mem&Gl&Dx&Bx&Cx&Push&End).
intros M;exists x,z.
assert(Mx:mapped x)by(split;[rewrite Cx;exact(proj1(YI _ _ _ _ Clear M))|rewrite Dx;exact(proj2(YI _ _ _ _ Clear M))]).
refine(conj Mx(conj _(conj _(conj _(conj _(conj Push End)))))).
- exact(eq_trans Gl G).
- exact(eq_trans Dx D).
- exact(eq_trans Bx B).
- intros a I;rewrite Mem;exact(W a I).
Qed.
End QbcW.
Module QbcX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcU QbcT QbcW Q3c QbX9 QZ Q6Z QU Qkq Q4s Qb3w Qaa QbQ Qap Qam QaG QmG Qb9c QaM Qbc QN Qaeh Qjf Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition call_data_exp:exp 64:=match Yby with Seq _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition sender_read:=Dec(strlit "msg")One(Yhb 112) (Dec(strlit "sender_address")One YVL sender_site).
Lemma YgYd:Yby=Seq size_guard(Dec(strlit "call_data")One call_data_exp(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq Yg6Y sender_read))).
Proof. reflexivity. Qed.
Definition YK6(en x:S)ev:Prop:=globals x=globals en/\memaddrs x=memaddrs en/\be x=be en/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory en a).
Lemma sender_path(en x:S)ev bs msg:code en=Yi ->YH ev ->YF en ev ->empty_word en ->Yz8 en ev msg bs ->w2n msg+176<=scratchStart ->caller_path account_mark sender_site x Yby en ->YK6 en x ev/\exists addr,Ya x(strlit "sender_address")addr/\Ycv bs addr.
Proof.
intros C Fr Ev(w&Empty) (pm&addr&Ptr&Field&Key&Loc)Bound Path.
rewrite YgYd in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdIM _ _ _ _ _ Guard)as ->.
destruct(YYu _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YYu _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&Emp&P2).
destruct(Qb3w.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YYu _ _ _ _ _ _ _ _ P3 eq_refl)as(m&Read&P4).
destruct(YYu _ _ _ _ _ _ _ _ P4 eq_refl)as(v&ReadAddr&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_).
destruct(YgYb(set_var(strlit "empty")empty(set_var(strlit "call_data")cd en))y ev w C Ev Empty Clear)as(G&W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:YF y ev)by(unfold YF;rewrite G;exact Ev).
assert(P:Yl y ev 112=panSem.Word pm).
{ unfold Yl;rewrite W;[exact Ptr|].
intros i I Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
assert(A:Yl y pm 32=panSem.Word addr).
{ unfold Yl;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal(@w2n 64))in Eq.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite(Yq ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qb9c.loaded_word y _ _ pm m(YdQ y _ _ 112 Ey)P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in*.
assert(M:Ya z(strlit "msg")pm)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qb9c.loaded_word z _ _ addr v(Ybj z _ _(n2w 32)M)A ReadAddr)as ->.
exists addr;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Key].
Qed.
End QbcX.
Module QWa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcT QaM QbcU QbcX QbX9 QT QU Qkq QVx QbQ Qap QaG QmG QQ Qf2 Qbc Qac QJ Qab QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition after_sender:=match sender_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition sender_args:=[Var Local(strlit "sender_address"):exp 64].
Lemma sender_binding:sender_site=DecCall(strlit "sender")One(strlit "get_account")sender_args after_sender.
Proof. reflexivity. Qed.
Definition YgYe(en mid:S)ev bs r:Prop:=exists x ls rt z val last addr,caller_path account_mark sender_site x Yby en/\reached Yby en sender_site x/\YK6 en x ev/\ QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt/\ reached Yby en(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\ Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs addr/\ evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ reached Yby en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\ evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\ Yj mid=Yj last.
Lemma YgYf(en mid:S)ev msg bs r:mapped en ->YH ev ->YF en ev ->empty_word en ->Yz8 en ev msg bs ->w2n msg+176<=scratchStart -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YgYY en mid r ->YgYe en mid ev bs r.
Proof.
intros M Fr Ev Emp Target Bound Flow(x&y&Path&Site&Bind&Exit).
destruct(sender_path en x ev bs msg(proj1 M)Fr Ev Emp Target Bound Path)as(Clear&addr&A&Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,QJ.entry_call x(strlit "get_account")sender_args b ls rt/\ evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ shape_of val=One/\shape_of val=rt/\ evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\ Yj y=Yj last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _(conj _(conj Key(conj Run(conj _(conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QVx.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QVx.YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeU(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjH(b,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
End QWa.
Module QbcY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcT QaM QbcU QbcX QbX9 QT Qkq QVx Qap QQ Qf2 Qbc QJ Qab QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import QWa Qf2 QCw.
Definition YgYg:=match after_sender with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YgYh:after_sender=DecCall(strlit "insufficient")One(strlit "u256_lt")YgYg gc_t1.
Proof. reflexivity. Qed.
Lemma YgYi(s z:S)b ls rt r:code s=Yi ->QJ.entry_call s(strlit "u256_lt")YgYg b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->Yj z=Yj s.
Proof.
intros C(vs&A&Look&_)Run.
assert(Fn:FLOOKUP Yi(strlit "u256_lt")=Some( [(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])], (Yh guestFn_u256_lt,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YCM(fun x:S=>x) (fun _=>false)ltac:(intros f B;discriminate B) (Yh guestFn_u256_lt)eq_refl(set_locals ls(dec_clock s))z r C Run).
Qed.
Lemma YgYj(s t:S)r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->exists u last,reached after_sender s gc_t1 u/\Yj u=Yj s/\ (forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\ evaluate(gc_t1,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Flow Bind;rewrite YgYh in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "u256_lt")YgYg b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=One/\shape_of val=rt/\ evaluate(gc_t1,set_var(strlit "insufficient")val(set_locals(locals s)z))=(r,last) /\ Yj t=Yj last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ exists(set_var(strlit "insufficient")val(set_locals(locals s)z)),last.
refine(conj _(conj(YgYi _ _ _ _ _ _(proj1 M)Entry Run)(conj _(conj Tail End)))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QVx.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QVx.YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeU(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(YjH(b,set_locals ls(dec_clock s))(proj1 M)(YsZ s _ YgYg b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
Import QbOP.
Lemma YgYk:YfYc=Seq Yfxy(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.
Lemma YgYl(s t:S):evaluate(YfYc,s)<>(None,t).
Proof.
rewrite YgYk;intro E.
destruct(seq_split _ _ _ _ _ E)as[(m&_&Run)|(Bad&_)];[|contradiction].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.
Definition YgYm(s t:S)r:Prop:=exists u last,reached after_sender s Ygg u/\Yj u=Yj s/\ (forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\ evaluate(Ygg,u)=(r,last) /\Yj t=Yj last.
Lemma YgYn(s t:S)r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) -> (exists u last,Yj u=Yj s/\evaluate(YfYc,u)=(r,last) /\Yj t=Yj last) \/YgYm s t r.
Proof.
intros M F E;destruct(YgYj s t r M F E)as(u&last&Visit&Eq&Keys&Run&Exit).
rewrite(proj2 gc_cut1)in Visit,Run.
destruct(seq_split _ _ _ _ _ Run)as[(m&Guard&Tail)|(_&Guard)].
- pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(YgYl u m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-.
right;exists u,last;exact(conj R(conj Eq(conj Keys(conj Tail Exit)))).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct F as[(v& ->)|(v& ->)];destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard;destruct(negb _)in Guard;try solve[rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;discriminate Guard];left;exists u,last;exact(conj Eq(conj Guard Exit)).
Qed.
End QbcY.
Module QbcZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV QT Qqq Qav Qap QQ Q1c QbSU Qac ReachKey Qaq QJ QN QCO QbST.
Import Qcf QU Qad QuM QDc Q9A Qaa.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Definition cost_call(q:prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") |_=>false end.
Definition YgYo:=Eval vm_compute in grow_bad cost_call[]20.
Definition YgYp f:=negb(Ydz YgYo f).
Definition YgYq op q:=cost_call q&&match q with|panLang.DecCall _ _ _[Var Local name]_=>negb(bool_decide(name=YhS op)) |_=>true end.
Example cost_closed:forallb(YaD cost_call YgYp)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example funds_cost_scan op:(op=241 \/op=242) ->donly cost_call YgYp 8(YeM op)=true/\ rrk_check cost_call YgYp(fun _=>true)(fun _=>true)(YhS op)(YNS op)=true/\ forallb(YaD(YgYq op)YgYp)(functions guestAst)=true/\ excludes_site(YgYq op)YgYp(YeM op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma YgYr {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->Ygs e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(YgS9 op Op)as(Cut&_&Scan&_).
destruct(funds_cost_scan op Op)as(Only&Check&Closed&No).
assert(Mk:cost_call site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(YgAP cost_call YgYp(YhS op)cost_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(YgAG cost_call YgYp(fun _=>true)(fun _=>true)(YhS op)(YNS op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdFD;intros;exact I)cost_closed(YNS op)Check z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)No At)as E.
unfold YgYq in E;rewrite Mk in E.
assert(Args:args=[Var Local(YhS op)]).
{ destruct site;try discriminate E;destruct Here as(_& <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Lemma YgYs(e:state 64 HostMemory.HostMemory)ev bs tx p ls rt:mapped e ->YH ev ->Ya e(strlit "addr")(ev+n2w 240)%w ->QJ.entry_call e(strlit "ext_code_of")[Var Local(strlit "addr")]p ls rt ->YHd bs tx(set_locals ls(dec_clock e)).
Proof.
intros M(Floor&Roof&_)Key(vs&Av&Look&_).
exists(ev+n2w 240)%w;split.
- cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
- left;change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbcZ.
Module Qbca.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QXi QSf QbZE Qas QT Q0X QDc QdX Qaa Qap Qft QaE Qfp QQ Qac Qaq QJ Qab Qaj QN QG Qae Qak QbcZ QU QmL Qar QzG Qbl Q9A QbZJ QbYv QbYu QO0 QbX9 Qbh Qaku QyM Qbv Qajt QKv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgYt ev rec a(x y:S):YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->fresh_step x y ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After Step((Wa&Lx& (((Rt&Cache&Idx) &Handles) &O&L) &Saved) &Bg).
destruct(YgSF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Gap Clear Before After Step(conj(conj Wa Lx)Bg))as((Wy&Ly) &By).
destruct Step as(hp&stop&Frame&Keys&Hi).
pose proof(YIP x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt Frame)as Ry.
destruct Frame as[H P Al Bounds _ _ D B Keep].
destruct(proj2(YgR8 bs pl rows n bo arr tx log builder msg fence first x y hp Rt Ry H D B(fun q _=>Keep q))O L)as(Low&Rest).
refine(conj(conj Wy(conj Ly(conj(conj(conj(conj Ry _)_)Rest) (YrG s x y ev msg Saved(conj Low _)))))By).
- exact(Ydei x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt H P(proj1 Bounds)Cache Idx D B(fun q End _=>Keep q End)).
- pose proof Rt as(h&_&_&_&Ptr&_&_&_&_&_&Top&End&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall j,j+8<=176 ->load_table(memory y)msg j=load_table(memory x)msg j).
{ intros j Off;unfold load_table;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
- intros q High;apply Hi;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
Qed.
Lemma Yl9 ev rec a(x y:S):YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After E D B((Wa&Lx& (Ix&Rest) &Saved) &Bg).
destruct(YgSG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x y E D B(conj(conj Wa Lx)Bg))as((Wy&Ly) &By).
destruct(YgR5 x x y tx msg(conj eq_refl Rest)E D B)as(Low&More).
refine(conj(conj Wy(conj Ly(conj(conj(lookup_handles_data x y _ _ _ _ _ _ _ _ _ _ _ _ Ix E D B)More) (YrG s x y ev msg Saved(conj Low _)))))By).
intros q _;exact(f_equal(fun m=>m q)(f_equal fst E)).
Qed.
Definition YgYu(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ Ye0 ev u a/\Yfq ev u a/\cellP s ev u a(memory s a) /\ (f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args/\ reached(before_mark Yb8(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "warm_address" ->~YGQ(set_locals ls(dec_clock x))ev) /\ (f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\ (f=strlit "ext_code_of" ->~YHd bs tx(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\ ~Live ev u a z.
Theorem YgYv h op ev: (op=241 \/op=242) ->let f0:=Yax op in Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->mapped h ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgSQ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgYu h f0 ev.
Proof.
intros Op f0 E Ga Root Mh Before After Safe(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Cold&Site&Ext&Sender&Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb8(Yh f0))h YjG en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Addr:Ya en(strlit "addr")(ev+n2w 240)%w).
{ exact(YgYr op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args _ ls rt At Here Enter). }
exfalso;apply Lost.
refine(Y6b en z val(Live ev rec a)Mx Run(fun u v=>Yl9 ev rec a u v Fr Gap Clear Before After) (fun u I=>proj2(proj2 I)) (fun u v=>YgYt ev rec a u v Fr Gap Clear Before After)_).
intros b l ty v y Ent Body.
assert(AtEn:Live ev rec a en)by exact(Yl9 ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX).
assert(Call:YJ YjG(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
exact(Safe rec a _ _ en b l ty v y Fr Gap Clear Call Path AtEn Ent Body(YgYs en ev bs tx b l ty Mx Fr Addr Ent)).
Qed.
End Loss.
End Qbca.
Module QWb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QSf QbZE Qas QT QeY Qan Qap Qah QQ Qba QeU Qac Qai QJ QY QN QbHO QG QyM QaV Qaq Qak QEF QrV Qi9 QAb Qhq Qaa Qb1 Qli QlI QbD Qar QZ Q9A.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YUN(s t:S)ev rec:YaE s ev rec ->w2n rec+104<=w2n ev -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->record_words s t rec.
Proof.
intros St Gap Keep i I;unfold Yl;apply Keep.
rewrite Yq by(pose proof(w2n_lt ev);lia);pose proof(YcS s ev rec St);lia.
Qed.
Lemma YrM(s x t:S)rec:record_words s x rec ->record_words x t rec ->record_words s t rec.
Proof. intros A B i H;exact(eq_trans(B i H)(A i H)). Qed.
Lemma Y8z(start x z:S)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->record_words x z rec.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros i I;unfold Yl;apply Hz.
all:pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;try(intro Eq;apply(f_equal w2n)in Eq);rewrite ?Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgYw input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->record_words x z rec.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
intros i I;unfold Yl.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(YfdT input ctxt s0 k sys sys en z target v(rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End QWb.
Module QSI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbcY QWa QbcG QbX9 Q9A Qbca QYw QEF QWb QSf Qas QZ QT QU Qkq Qb1 Qap QaE QaY QCw QQ Qf2 Qac QJ Qab Qaj Qbv Qae9 QN Qa7 Qlu QYW QaR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YnJ:=[Var Local(strlit "contract_address"):exp 64].
Definition YsG:=panLang.Call(Some(None,None))(strlit "warm_address")YnJ.
Definition YgYx:=match Ygg with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma YgYy:Ygg=Seq YsG YgYx.
Proof. reflexivity. Qed.
Theorem YgYz(x t:S)ev rec a ca:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YyJ x(load_table(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YsG,x)=(None,t) ->Yfz x t bs tx msg fence first/\Live ev rec a t/\record_words x t rec/\ (forall q,scratchStart<=w2n q ->memory t q=memory x q).
Proof.
intros M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write.
unfold YsG in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnJ p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnJ extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a YnJ p l sh _ M Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body I(ex_intro _ ca(conj Arg Safe)))as((Wz&Dz&Lz) &Bg).
destruct(YgS7 x z ev YnJ p l sh val bs pl rows n bo arr tx log buf msg fence first ca M Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split.
{ assert(Self:Ywh x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split|split]|exact(conj Bf Ga)].
- intros owns R;exists owns;auto.
- exact(conj(proj1(proj2 Wa))(conj(proj1(proj2(proj2 Wa)))eq_refl)).
- split;intros;assumption.
- exact Lx. }
pose proof(Y8Q x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a YnJ p l sh _ M Fr Gap Cls Before After Self Enter Body I(ex_intro _ ca(conj Arg Safe)))as Back.
intros owns R;destruct(proj1(proj1(proj1 Back))owns R)as(more&Rz&Ext).
exists more;exact(conj(YhE z(set_locals(locals x)z)bs tx msg fence first more eq_refl Rz)Ext). }
split;[|exact(conj(YUN x z ev rec(proj1(proj2 Wa))Gap High)High)].
refine(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z(set_locals(locals x)z)Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
Qed.
Definition YgZ0(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Ygg u/\Yj u=Yj post/\ evaluate(YsG,u)=(None,w) /\reached after_sender post YgYx w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgYx,w)=(o,final) /\Yj last=Yj final.
Theorem YgZ1(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YyJ post(load_table(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->YgYm post last o ->YgZ0 post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow(owns&R&Own) (u&final&At&Eq&Loc&Run&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite YgYy in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w&Warm&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold YsG in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(YjH(YsG,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya;rewrite Loc by discriminate;exact Key).
assert(SafeU:YyJ u(load_table(memory u)ev 168)ca).
{ change(YyJ(Yj u)(load_table(memory(Yj u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
destruct(YgYz u w ev rec _ ca Mu Fr Gap Cls Before After KeyU SafeU Lu Warm)as(Pres&Lw&Rec&High).
destruct(Pres owns(YhE post u bs tx msg fence first owns Eq R))as(more&Rw&Ext).
exists u,w,final;refine(conj At(conj Eq(conj Warm(conj _(conj _(conj Lw(conj _(conj _(conj(ex_intro _ more(conj Rw(Ext ca 24 Own)))(conj Tail Exit)))))))))).
- rewrite YgYy in At;exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)).
- unfold Ya;rewrite(Yil _ _ _ _ Warm);exact KeyU.
- intros i I;unfold Yl;rewrite<-(f_equal memory Eq:memory u=memory post);exact(Rec i I).
- intros q Q;rewrite<-(f_equal memory Eq:memory u=memory post);exact(High q Q).
Qed.
End Loss.
End QSI.
Module Qbcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QSI QT QU QVx QQ Qf2 Qbc QJ Qab QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition YWE:=match YgYx with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YgZ2:YgYx=DecCall(strlit "alive")One(strlit "is_account_alive")YnJ YWE.
Proof. reflexivity. Qed.
Theorem YgZ3(s t:S)r ca:mapped s ->Ya s(strlit "contract_address")ca -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YgYx,s)=(r,t) ->exists ls z val last,let en:=set_locals ls(dec_clock s)in let post:=set_var(strlit "alive")val(set_locals(locals s)z)in reached YgYx s(Yh guestFn_is_account_alive)en/\ Ya en(strlit "addr")ca/\ evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return val),z) /\ reached YgYx s YWE post/\Ya post(strlit "contract_address")ca/\ evaluate(YWE,post)=(r,last) /\Yj t=Yj last.
Proof.
intros M Key Flow Bind;rewrite YgZ2 in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "is_account_alive")YnJ b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=One/\shape_of val=rt/\ evaluate(YWE,set_var(strlit "alive")val(set_locals(locals s)z))=(r,last) /\ Yj t=Yj last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[YnJ extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QVx.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QVx.YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeU(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YjH(b,set_locals ls(dec_clock s))(proj1 M)(YsZ s _ YnJ b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qbcb.
Module Qbcc.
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
Import Qbq QT Qa4 Qav QLr Qc6 Qce QbH QQ Qe3 Qfd Qij QaS Qcw QD5 QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Example paid_opt_frame_globals:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_get_account_optional)=true/\ call_global_check(strlit "cur_cont")(enabled(YHB(strlit "cur_cont")))(Yh guestFn_get_account_optional)=true/\ call_global_check(strlit "evm_empty")(enabled(YHB(strlit "evm_empty")))(Yh guestFn_get_account_optional)=true/\ call_global_check(strlit "frame_mem_ptr")(enabled(YHB(strlit "frame_mem_ptr")))(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example paid_opt_scratch_check:arena_check Ydca(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Example paid_opt_heap_checks:check_marks[] (Yh guestFn_get_account_optional)=true/\Yg8(Yh guestFn_get_account_optional)=true/\ excludes_site Ynb Yno(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgZ4 {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YdcZ YdcX(YdcY sp))as Env.
exact(Yqo _(YXT sp)_ Env _ paid_opt_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem YgZ5 {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_get_account_optional,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct paid_opt_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbU _ _(@Yoh F _)_ G1 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G2 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G3 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G4 s t r C Run).
Qed.
Theorem YgZ6 {F}(s t:state 64 F)low ret:code s=Yi ->YaJ low(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;destruct paid_opt_heap_checks as(A&B&Cc).
exact(Yie _ s t low ret C A B Cc Init Run).
Qed.
End Qbcc.
Module Qbcd.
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
Import QeO QaB Qc7 Qas QT QU QQ Qnz QO5 Qac Qkt QJ QgY Qab Qnu QaJ QN QaT Qbab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>Yfp x tx 8 20).
Local Abbreviation BK:=(fun x:S=>Yfp x bs 72 20).
Variables(root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y,RM x ->Yj y=Yj x ->P x ->P y.
Hypothesis Tx:forall x y key,RM x ->RM y ->mapped x ->TK x key ->Ya x(strlit "addr")key ->evaluate(Yep 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v,RM x ->RM y ->mapped x ->BK x key ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y/\P y.
Lemma YgZ7(s t:S):RM s ->Yj t=Yj s ->P s ->RM t/\P t.
Proof.
intros R E I;exact(conj(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ E R)(Frame s t R E I)).
Qed.
Lemma YgZ8(s t:S)key:RM s ->mapped s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->P s ->RM t/\TK t key/\BK t key/\P t.
Proof.
intros R M K B A Run I.
destruct(Yg83 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M R K A Run)as(T&Kt).
exact(conj T(conj Kt(conj(YgUZ s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R B(or_introl eq_refl)M A Run)(Tx s t key R T M K A Run I)))).
Qed.
Lemma YgZ9(s t:S)key ret:reached root start block_lookup_tail s ->RM s ->BK s key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Same|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(YgZ7 s t Tables Same I).
- destruct(YgZ7 s mark Tables Entry I)as(Rm&Im).
pose proof(path_mapped _ _ _ _ Map AtMark)as Mm.
pose proof(YoZ s mark bs 72 20 key Entry Phase)as Bm.
destruct(Yg84 mark marked bs pl rows n bo arr tx log builder msg fence first key value Mm Rm Bm Key Write)as(Rz&_).
destruct(YgZ7 marked before Rz Next(Block mark marked key value Rm Rz Mm Bm Key Write Im))as(Rb&Ib).
destruct(Witness before done_ ret AtWitness Rb Read Ib)as(Rd&Id).
exact(YgZ7 done_ t Rd Exit Id).
Qed.
Theorem Y8D(s t:S)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Yoe(Yh guestFn_get_account_optional)).
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgZ8 s u key Tables Ms Phase B Addr Mark I)as(Ru&Ku&Bu&Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(YgZ7 u t Ru Same Iu).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
destruct(YgZ7 u mark Ru Entry Iu)as(Rm&Im).
destruct(YgZ8 mark marked key Rm Mm(YoZ u mark tx 8 20 key Entry Ku) (YoZ u mark bs 72 20 key Entry Bu)AddrM MarkM Im)as(Rz&_&Bz&Iz).
destruct(YgZ9 marked last key value AtBlock Rz Bz(YFZ mark marked key AddrM MarkM)Read Iz)as(Rl&Il).
exact(YgZ7 last t Rl Exit Il).
Qed.
End Account.
End Qbcd.
Module Qbce.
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
Import QeO QbNf QbNg QbNh Qbcd Qc7 Qas QZ QT QU Qrz QaL QQ QJ Qab Qnu QaJ QaR QN Qau Qat QLj QaT Qae QcU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YD b len a ->memory y a=memory x a) ->P x ->P y.
Lemma YgZA(s t en fin:S)base off key ret:mapped s ->Yj en=Yj s ->Yj t=Yj fin ->Yfp s base off 20 key -> (forall tab,Yan s base off tab ->Yfw6 en bs tx tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Own s/\P s ->Own t/\P t.
Proof.
intros M Entry Exit(hp&r&H&Slot&R&W&Q)Pick Key V Body(Tables&I).
destruct(Pick _ Slot)as(A&T).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Target:mark_key en(Yo r)key).
{ exists hp,r;split;[change(Yn(Yj en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(YiZ s en hp r Entry R)(or_intror Q))). }
destruct(Yfw8 en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)A(Yfw2 en O _ key Target)T Key V Body)as(Final&Protected&_).
split;[exact(Ywg fin t bs tx msg fence first O Exit Final)|].
refine(Carry s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
Theorem YgZB root(start s t:S)key ret:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Y8D bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(Ywg x y bs tx msg fence first O E O0)|].
exact(Carry x y(fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Ymj x y 8 "addr" tx(Yo row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(YgZA x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yl(Yj en)tx 8=Word(Yo row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Yp7 x y bs(Yo row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgZA x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
End Qbce.
Module Qbcf.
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
Import Qbce QT QU QQ QtJ QJ Qnu QaJ QaR QN QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem resident_frozen {F} root(start s t s0:state 64 F)base key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(YgZB bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR(frozen owns base s0) (frozen_owned owns base s0)root start s t key ret Map Visit Tables Phase Block Addr Run _(conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit(conj Rx Own)Read).
Qed.
End Qbcf.
Module Qbcg.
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
Import QbNb Qhr Qml QcD Qju QbUo Qbcf Qc7 QT Qag QU Qan Qah QnM QS3 QQ QbF QtJ Q2b Qac Qai Qp9 Qaf QJ QbR Qnu QY QSv QaJ QaR QQ6 QN QG Qae QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZC input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(YjX input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QS3.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(YyS input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf4c en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfvi ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgIQ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
End Qbcg.
Module Qbch.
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
Import QeO QaB QT QU QbFZ Qah QQ QbF QO5 Qac Qai QJ QgY Qab Qbj Qnu QY QaJ QN QsA QG QaT Qaj9 Qaji.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition optional_tail_h:=Yoe(Yh guestFn_get_account_optional).
Theorem YgZD input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yfp en tx 8 20 target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
destruct(Yg83 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra&Next).
pose proof(YdaS en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YdcH en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yx7)by(unfold Yx7;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(YzX _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yg83 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm(YoZ after m tx 8 20 target Fm Next)K2 Write)as(Rz&_).
pose proof(YdaS m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YdcH m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya7 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfYn input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qbch.
Module Qbci.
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
Import QeO QbYv Qbcd QT QU Qan Qah QS3 QQ QbF Qac Qai QJ Qnu QY QaJ QQ6 QN Qat QG QaT QbE Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZE input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YgR7 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YgR7 bs pl rows n bo arr tx log builder msg fence first).
pose proof(@paid_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(paid_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
pose proof R as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybv x tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Ymj x y 8 "addr" tx(Yo item)addr(proj1 Mx)TG Slot A Mark)as(en&fin&ret0&Tab&Key&V&Entry&Body&Exit).
exact(paid_set bs pl rows n bo arr tx log builder msg fence first x y en fin _ _ _ R T Mx Entry Exit(or_intror(or_introl(proj2 Slot)))Tab Key V Body).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(YgRA bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YgR8 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qbci.
Module Qbcj.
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
Import Qx1 Qbcd QajU QT QU Qan Qah Qf8 Qul QQ Qac Qai QJ QaU Qec Qnu QN QG Qaz QaT Q4W QajX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZF input ctxt s0 k sys s t rv key lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->Yd5 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor Low(R&C&Idx)Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=YE bs).
refine(Y8D bs pl rows n bo arr tx log builder msg fence first main sys Ms(fun x=>Ygz x tx buf/\Yb0 x bs tx)_ _ _ _ s t key rv Site R Tk Bk Addr Run(conj C Idx)).
- intros x y _ E(A&B);exact(conj(Yj5 x y _ _ E A)(Yek x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark(Cache&_&Bl).
pose proof(Y6R x y bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" a Rm Cache(or_introl eq_refl)eq_refl Mx A Mark)as Cy.
pose proof(Ydar x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" a Rm Bl(or_introl eq_refl)Mx A Mark)as By.
destruct(Yg83 x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 a(or_introl eq_refl)ltac:(cbn;lia)Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark(Cache&Ac&_).
pose proof(Ydbz x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(YdaJ x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(Yg84 x y bs pl rows n bo arr tx log builder msg fence first a v Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read(Cache&Index).
pose proof(YaP _ _ _ _ Hit)as End;rewrite Read in End;cbn[snd]in End.
exact(Ydc3 input ctxt s0 k sys x y lower bs pl rows n bo arr tx log builder msg fence first buf v D Sys Hit U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
End Qbcj.
Module Q00.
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
Import QaD QbZ Qbcf QT QU Qan Qah QS3 QQ QbF QtJ Q2b Qac Qai QJ QkM Qnu QY QSv QaJ QaR QQ6 QN QG QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall O:word 64->N->Prop,Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
exact(resident_frozen(Yh guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
Qed.
Theorem YgZG input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ycb s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
apply(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
exact(proj1(proj2(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88))).
Qed.
End Q00.
Module Qbck.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD Qbch Qbcj Q00 Qb2 QT QU Qan Qaa Qap Qajt QdJ Qba QeU Qbac Qai QJ QaU Qbv Qnu QY QN Qau QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yi evaluate.
Theorem YgZH input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account_optional in reached QG.entry_call start main sys ->reached main sys opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yff en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yfp en tx 8 20 target ->Yfp en bs 72 20 target ->YH child ->Ydk en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydk t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix&Handles)Key Tk Bk Fr(_& (floor&Rows) &Links)Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(YgZF input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia)Ix Tk Bk Key Run)as It.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(YaP _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_&_&Keep).
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qajt.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F&B&Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YgUb input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first child target sp D At U P Low(conj F(conj B Align)) (conj R(conj Links(ex_intro _ floor(ex_intro _ rowA(ex_intro _ rowB(conj Fit Rows)))))) (or_intror Tk)Key(or_intror Bk)Sp Cap Run)as(_&stop&a&b&_&New).
exists a,b;split;[exact(proj1 It)|split;[exists stop;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(YgZD input ctxt s0 k en t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first D At R Tk Key Sp);try assumption;rewrite Yq by lia;lia. }
unfold Ybi;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qbck.
Module Qbcl.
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
Import QaD Qb9V QbUo Q00 QT QU Qb9a QDW Qve Qan Qai Qaf QJ Qnu QaJ QN Qau QG QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZI input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yv0 t bs pl rows n bo arr tx log builder msg fence first L/\ frozen(YIv(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(YgIQ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YD in Cell;lia.
Qed.
End Qbcl.
Module Qbcm.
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
Import QaD Qb9k QbNl Qbcd QT QU Qan Qah QS3 QQ QbF Qac Qai QJ Qnu QY QaJ QQ6 QN QG QaT QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZJ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfwH bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YfwH bs pl rows n bo arr tx log builder msg fence first).
pose proof(@YfwI HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(YfwJ bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YfwJ bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Be&_).
refine(YfwK bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+intro a;exact(Y51 x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark tx 72 a(or_introl(or_intror(conj eq_refl eq_refl)))).
+intros hp;exact(Yf3p x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark(or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(YfwN bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YfwL bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qbcm.
Module Q9M.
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
Import QbUo QbUp Qb9Z Qbcl Qbcm QT QU Qb9a Qwr Qan Qvo QaE Qai Qaf QJ Qnu QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZK input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yn s hp ->Yf30 s t tx hp ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(YgZI input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(YgIQ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Ydo t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YgIT s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YD in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YD in Cell;lia|].
exists log,YP;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YD in Cell;lia.
Qed.
Theorem YgZL input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YgZJ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(YgZK input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
End Q9M.
Module Qbcn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm Qe5 Qbcc QbX9 Q9A QbZ Qbcg Qbch Qbci Qbck Q00 Q9M QbZE QE5 Qas QZ QT QU Qan Qaa Qap Qah QaE QQ Qba Qac Qai QJ QaU Qnu QY QN Qkc QG QdU Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgZM input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->Yfp en tx 8 20 target ->Yfp en bs 72 20 target ->C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->Ycb en z bs tx msg fence first/\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Kp Kb(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(YgZH input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Visit U P Time Sponge Order Ix Addr Kp Kb Fr Linked Sp ltac:(lia)Run)as(Iz&aa' &ak' &Lz).
pose proof(YgZG input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run T Sponge target Kp Kb Addr RM)as Own.
assert(R:Yfz en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YgZD input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
destruct(proj2(YgZE input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W&Rest).
split;[exact Own|split;[exact High|]].
pose proof(YgZ5 en z _(proj1 M)Run)as Keys.
pose proof(YgZ4 en z sp ret M Sp Run)as Sz.
split.
- split.
+split;[exact(Yrd o en z _ _ _ _ _ Reg R)|].
refine(YgRv en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(YrG o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
*intros L I;exact(YgZL input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
*intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(YgZC input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+refine(YjP en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yl;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold Yn8 in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YgZ6 en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yn in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qbcn.
Module Qbco.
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
Import Qbf QCm Qbae Q9A Qbca Qbcn QE5 Qas QT QU Qan Qap Qah QaE QQ Qba QYW Qac Qai QJ Qaj QY Qnc QaR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YgZN input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Held z/\C z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yji en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YVb x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
destruct(YgZM input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Tk Bk Lx B)as(Res&High&Mid).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
{ exists owns;split;[|exact Own].
refine(YhE last _ bs tx msg fence first owns _ _);[reflexivity|].
refine(Yji y last bs tx msg fence first owns(Res owns Rx)Dom Byte _ _).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)). }
split;[apply(Move y);assumption|].
intros q Small;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(High q Small)].
Qed.
End Qbco.
Module Qbcp.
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
Import QCm Qbcb QWa QSI QbcG Q9A Qbca Qbco QE5 Qas QT QU QeY Qb1 Qan Qap QaE QQ Qba QYW Qac Qai QJ Qab QY QaR QN QG Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgZO(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YWE v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YWE,v)=(o,final) /\Yj last=Yj final.
Theorem YgZP input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgZ0 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->YgZO post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&_&High& (owns&R&Own) &Run&Exit).
destruct(YgZ3 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgZN input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))).
- exact(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhE z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qbcp.
Module QFf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QbX9 Q9A QO0 QHf QbZ1 QbZ2 QSf Qas QZ QT Qap QaO QaK Qcf QaG QbD Q7k QaE QV1 QdJ Qka Q3r Qbv Qnc QaR QN Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition gas_step(x z:S)ev:Prop:=globals z=globals x/\memaddrs z=memaddrs x/\be z=be x/\ (forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory z a=memory x a).
Lemma YgZQ(x z:S)ev r:code x=Yi ->YF x ev ->evaluate(Yh guestFn_charge_state_gas,x)=(r,z) ->gas_step x z ev.
Proof.
intros M A Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(conj(YfYJ x z r M Run)(conj D(conj B(YHt x z ev _ YbOb r M A(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run)))).
Qed.
Lemma gas_store(x z:S)ev dst val:YwN[64;72;192]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(None,z) ->gas_step x z ev.
Proof.
intros Safe Ev Run.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ x ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(conj(proj2(Ybr _ _ _ _ Run))(conj D(conj B(fun addr Far=>proj2(proj2(YbT _ _ _ _ _ _ A V Run))addr(Far i In))))).
Qed.
Lemma YgZR ev rec(x z:S):YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->gas_step x z ev ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w z/\ (forall q,w2n rec<=w2n q ->(forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w) ->memory z q=memory x q) /\ (forall owns,Y7 x bs tx msg fence first owns ->Y7 z bs tx msg fence first owns).
Proof.
intros Fr Gap Before After(G&D&B&W) ((Wa& ((Rows&Cache) &aa&ak&Linked) &Tx&Saved) &Bf&Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>64 ->i<>72 ->i<>192 ->Yl z ev i=Yl x ev i).
{ intros i Bound N1 N2 N3;unfold Yl;apply W;intros j J Eq.
apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
assert(High:Yp3 x z ev).
{ intros a A;apply W;intros i I;apply YdE0;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yl z ev i=Yl x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ split;[intros q _;exact(W q)|].
intros owns R;exact(Yji x z bs tx msg fence first owns R D B ltac:(intros;now rewrite G)Low). }
split.
2:{ split.
- unfold Yad,load_table in Bf|-*;unfold Yl in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold YZ,YaH;rewrite G;exact Ga. }
split.
- refine(proj1(YgRM s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YEd x x eq_refl)))).
+intros i I Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[Ykg List.In]in I;lia.
+intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto.
- split.
+split.
*split.
-- intros L Seed;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
*exists aa,ak;exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+split;[exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End QFf.
Module QFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb QFf QSI QT Qkq QaO Qcf QaG QaY QCw QV1 QQ Qbc Qac QJ Qab QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition YIm:=DecCall(strlit "deployable")One(strlit "account_deployable")YnJ gc_t2.
Definition YgZS k:=k=strlit "contract_address" \/k=strlit "sender_address".
Definition YYV(s t:S):=forall k,YgZS k ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Definition YgZT(s t:S)ev r:=gas_step s t ev \/exists u last,reached YWE s YIm u/\gas_step s u ev/\YYV s u/\ evaluate(YIm,u)=(r,last) /\Yj t=Yj last.
Lemma YgZU(s u t:S)ev:gas_step s u ev ->gas_step u t ev ->gas_step s t ev.
Proof.
intros(G&D&B&W)(G' &D' &B' &W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun q I=>eq_trans(W' q I)(W q I))))).
Qed.
Definition YgZV ev(p:prog 64):=forall(s t:S)r,mapped s ->YF s ev -> (r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(p,s)=(r,t) ->gas_step s t ev/\(r=None ->YYV s t).
Lemma YgZW ev args:YgZV ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Act F E;split.
2:{ intro Eq;subst r;intros k _;now rewrite(Yil _ _ _ _ E). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(clock s=?0)in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)charge_lookup L)as ->.
destruct(evaluate(Yh guestFn_charge_state_gas,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(YgZQ(set_locals ls(dec_clock s))z ev o(proj1 M)Act Body)as Step.
destruct o as[[| | | |v|tag ex|evt]|];try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];injection E as _<-;exact Step.
- injection E as _<-;exact Step.
Qed.
Lemma YgZX ev k e:~YgZS k ->YgZV ev(Assign Local k e).
Proof.
intros Ne s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)end.
injection E as<- <-;split;[repeat split;intros;reflexivity|].
intros _ name H;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma YgZY ev dst val:YwN[64;72;192]dst val=true ->YgZV ev(panLang.Store dst val).
Proof.
intros Safe s t r M Act F E.
assert(r=None).
{ pose proof E as B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s dst)as[[[ptr]| |]|],(eval s val)as[v|];try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate B).
destruct(mem_stores _ _ _ _)in B;[injection B as<- <-;reflexivity|destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate B]. }
subst r;split;[exact(gas_store s t ev dst val Safe Act E)|].
intros _ k _;now rewrite(proj1(Ybr _ _ _ _ E)).
Qed.
Lemma YgZZ ev p q:YgZV ev p ->YgZV ev q ->YgZV ev(Seq p q).
Proof.
intros P Q s t r M Act F E.
destruct(seq_split _ _ _ _ _ E)as[(u&A&B)|(N&A)].
- destruct(P s u _ M Act(or_introl eq_refl)A)as(U&L).
assert(Au:YF u ev)by(unfold YF;rewrite(proj1 U);exact Act).
destruct(Q u t r(YI _ _ _ _ A M)Au F B)as(V&K).
split;[exact(YgZU _ _ _ ev U V)|].
intros Eq k H;exact(eq_trans(K Eq k H)(L eq_refl k H)).
- exact(P s t r M Act F A).
Qed.
Lemma gas_if ev c p:YgZV ev p ->YgZV ev(If c p panLang.Skip).
Proof.
intros P s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
destruct(negb _)in E;[exact(P s t r M Act F E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;repeat split;intros;reflexivity.
Qed.
Definition YgZa ev(p:prog 64):=forall(s x t:S)r,mapped s ->YF s ev ->reached YWE s p x ->gas_step s x ev ->YYV s x -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(p,x)=(r,t) ->YgZT s t ev r.
Lemma YgZb ev p q:YgZV ev p ->YgZa ev q ->YgZa ev(Seq p q).
Proof.
intros P Q s x t r M Act Site X K F E.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ax:YF x ev)by(unfold YF;rewrite(proj1 X);exact Act).
destruct(seq_split _ _ _ _ _ E)as[(u&A&B)|(N&A)].
- destruct(P x u _ Mx Ax(or_introl eq_refl)A)as(U&L).
exact(Q s u t r M Act(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) (YgZU _ _ _ ev X U)(fun k H=>eq_trans(L eq_refl k H)(K k H))F B).
- left;exact(YgZU _ _ _ ev X(proj1(P x t r Mx Ax(or_intror F)A))).
Qed.
Lemma YgZc ev k sh e q:~YgZS k ->YgZa ev q ->YgZa ev(Dec k sh e q).
Proof.
intros Ne Q s x t r M Act Site X K F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|]eqn:A in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
destruct(bool_decide _)eqn:H in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(u:=st)in E end.
destruct(evaluate(q,u))as[o z]eqn:Run in E;injection E as -> <-.
assert(Loc:YYV s u).
{ intros name I;unfold u;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|exact(K name I)]. }
destruct(Q s u z r M Act(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ A(proj1(bool_decide_spec _)H)))X Loc F Run)as[G|(m&last&Visit&V&L&R&End)].
- left;exact G.
- right;exists m,last;exact(conj Visit(conj V(conj L(conj R End)))).
Qed.
Theorem YgZd ev:YgZa ev YWE.
Proof.
apply YgZc;[unfold YgZS;intros[H|H];discriminate H|].
apply YgZb.
- apply gas_if,YgZZ;[apply YgZX;unfold YgZS;intros[H|H];discriminate H|apply YgZW].
- apply YgZc;[unfold YgZS;intros[H|H];discriminate H|].
apply YgZc;[unfold YgZS;intros[H|H];discriminate H|].
apply YgZb;[apply YgZY;vm_compute;reflexivity|].
change(YgZa ev YIm).
intros s x t r M Act Site X K F E;right;exists x,t;exact(conj Site(conj X(conj K(conj E eq_refl)))).
Qed.
End QFY.
Module Qbcq.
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
Import Qbcp QFf QWa QFY QbcI Q9A QEF Qas QZ QU Qaa Qap Q7k QaE QQ Qac QJ Qab QY QaR QN Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgZe(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YIm v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YIm,v)=(o,final) /\Yj last=Yj final.
Lemma YUd(post v t:S)ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev -> (forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev -> (forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl t ev i=Yl post ev i).
Proof.
intros(_&End&_)Gap High(_&_&_&Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+apply High;lia.
+intros j J Eq;subst q;cbn in J;rewrite Yq in I by lia;lia.
- intros i I;unfold Yl;rewrite Keep.
+apply High;rewrite Yq by lia;lia.
+intros j J Eq;apply Qa7.YdI in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Theorem YgZf post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgZO s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\Yuw ev rec v last) \/YgZe post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZd ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YUd post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:Yuw ev rec v final).
{ refine(YgXo ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto. }
exact(YvR ev rec v final last Back(YHl ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YUd post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qbcq.
Module QTg.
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
Import QZ Qwr QN Qat QO0 QEF QbZ2 Qas Qap QaG Qan Qae QFc QwK Qfp Qkh QbD Qar QaT Qad Qaa Qbv.
Open Scope N_scope.
Local Opaque Yi evaluate.
Record fresh_output {F}(x z:state 64 F)(hp stop:word 64):Prop:={
fresh_old:Yn x hp;fresh_new:Yn z stop;fresh_aligned:aligned 3 stop;fresh_span:w2n hp<=w2n stop<=w2n Yy;fresh_globals:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;fresh_domain:memaddrs z=memaddrs x;fresh_byte:be z=be x;fresh_low:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;fresh_high:forall a,scratchStart<=w2n a ->memory z a=memory x a }.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YgZg i:i<=232 ->Yl z ev i=Yl x ev i.
Proof.
intros Bound;unfold Yl;apply(fresh_high _ _ _ _ Out).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgZh(s:state 64 F):forall a,w2n rec<=w2n a ->cellP x ev rec a(memory s a) ->Yad x ev ->YZ x ->cellP z ev rec a(memory s a) /\Yad z ev/\YZ z/\record_words x z rec.
Proof.
intros a LevelA(Stack&Bank&Cell)Buffer(h&fp&sp& (H&Fp&Sp) &L&_&A&B&C&_&Al&Als).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)H)as Eq;subst h.
pose proof(fresh_globals _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V&R&_) &_&e&r&E&T&_&Low&_).
unfold YF in V,E;rewrite R in T;now injection T as<-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply(fresh_high _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;intro Bad;subst k;destruct I as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];discriminate Eq. }
split.
- split;[exact(YKu x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !YgZg by lia;exact(Bank b cap)|].
rewrite<-Cell;exact(High a LevelA).
- split.
+unfold Yad,load_table in Buffer|-*;pose proof YgZg as Slots;unfold Yl in Slots;rewrite !Slots by lia.
rewrite G by discriminate;exact Buffer.
+split.
*exists stop,fp,sp;split.
-- unfold YaH;rewrite(G(strlit "frame_mem_ptr")ltac:(discriminate)),(G(strlit "scratch_ptr")ltac:(discriminate)).
exact(conj(fresh_new _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(fresh_span _ _ _ _ Out)as Span;change(w2n Yy)with scratchStart in Span.
exact(conj(N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ Out)(conj Al Als))))))).
*intros i I;unfold Yl;apply High;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
End QTg.
Module Q26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QaB QTg Qa4 Qb2g Qan QQ Qac QbC QJ Qab Qic QY QN Qu2 QG Qae Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgZi(s t:S):mapped s ->evaluate(Yg7,s)=(None,t) ->forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Run k Ne.
refine(YbU k _(YbM k 5)Yg7 _ s t None(proj1 M)Run).
assert(E:bool_decide(strlit "heap_ptr"<>k)=true)by(apply bool_decide_spec;congruence).
vm_compute in E|-*;rewrite E;reflexivity.
Qed.
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Lemma YgZj(start sys z b last t:S)main hp rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Seq empty_test final_account)b ->Yn z hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n hp ->Yj b=Yj z ->evaluate(Seq empty_test final_account,b)=(Some(panSem.Return rv),last) ->Yj t=Yj last -> (forall q,scratchStart<=w2n q ->memory t q=memory z q) ->exists top,fresh_output z t hp top.
Proof.
intros Map Base Sys Post Ptr Al Lim Front Init Tail Frame High.
destruct(YaG empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yj t=Yj u)by exact(eq_trans Frame(Ykz _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame b u hp top/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals u)key=FLOOKUP(globals b)key)).
{ assert(Pb:Yn b hp)by(change(Yn(Yj b)hp);rewrite Init;exact Ptr).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;split;[constructor;try assumption;try reflexivity;try(split;[lia|exact Lim])|];intros;reflexivity. }
assert(At:reached main sys Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(returning_empty_account_heap_frame start b u hp Map Base Root Pb Al Lim Front Empty)as(next&H&_).
exists next;exact(conj H(YgZi b u(path_mapped _ _ _ _ Map Root)Empty)). }
destruct Heap as(top&Hframe&Keys);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
exists top;constructor;try assumption.
- change(Yn(Yj t)top);rewrite Eq;exact Ht.
- intros key Ne;change(FLOOKUP(globals(Yj t))key=FLOOKUP(globals(Yj z))key).
rewrite Eq,<-Init;exact(Keys key Ne).
- change(memaddrs(Yj t)=memaddrs(Yj z));rewrite Eq,<-Init;exact Dom.
- change(be(Yj t)=be(Yj z));rewrite Eq,<-Init;exact Byte.
- intros q _ Bound;change(memory(Yj t)q=memory(Yj z)q);rewrite Eq,<-Init;exact(Older q Bound).
Qed.
End Q26.
Module Qbcr.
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
Import QaD QbTG Qwr Qvo QaE QeR Qbh QN Qau Qat QbTI QO0 QEF QbZ2 Qas Qap Qan QwK Qfp Qkh Qlb QaT Qct QTg.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya9 z ev rec) (Floor:w2n YG<=w2n bs).
Lemma YgZk(Q:word 64->Prop): (forall a,Q a ->memory z a=memory x a) ->YgDQ x z ev rec hp Q.
Proof.
intros Keep.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(conj St(conj(G(strlit "bs")ltac:(discriminate))(conj(G(strlit "ts")ltac:(discriminate))(conj Keep(conj _ _))))).
- intros i I;apply(YgZg x z hp stop ev rec Out Fr Gap);lia.
- exists stop;exact(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))).
Qed.
Lemma fresh_layout old fresh warm:Yhe x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
Lemma fresh_rows address lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbN z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(YgDe x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L Rows Lay After(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(YgZk _ _)).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];apply(fresh_low _ _ _ _ Out);try solve[unfold YD in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcE x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YD in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
End Qbcr.
Module Qbcs.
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
Import Qwr QeR QN Qau Qat QO0 QEF QbZ2 QcD Qju Qas Qap Qan QwK Qfp Qkh Qlb QaT Qct QTg Qbcr Qp9 Qe5 QbR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(St:Ya9 z ev rec) (Floor:w2n YG<=w2n bs).
Lemma YgZl ws item kb:w2n YG<=w2n ws ->YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low((h&H&_&_&Base&Ready) &Clear&Buf&q&old&fresh&warm&L&Sep).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)H)as E;subst h.
pose proof(Ydo x hp q(fresh_old _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yjd x z hp stop ws item Ready(proj1 Span) (G(strlit "ws")ltac:(discriminate))D B _).
intros b len a R C.
destruct(Yl7 x hp ws item Base Ready b len R)as(_&_&End).
unfold YD in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YuG x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))D B _).
intros a A;exact(Mem a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.
Lemma YgZm(s start:state 64 F)ws item kb:Ya1 start ws ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall w q key,YbV s w q key bs pl rows n bo arr tx log builder msg fence first ->YbV x w q key bs pl rows n bo arr tx log builder msg fence first ->YbV z w q key bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Work C w q key K.
destruct(live_cache_unique s ws item w q(proj1 C)(proj1 K))as(-> & ->).
exact(YgZl ws item key(proj1 Work)).
Qed.
End Fresh.
End Qbcs.
Module Qbct.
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
Import QbTG QbTH Qwr QeR QN Qau Qat QO0 QbX9 QEF QbZ QbZ2 Qas Qap Qan QwK Qfp Qkh QUO Qakx QaT Qa0 QdB Qkg QbE QmL Qct Qaa QTg Qbcr.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Fresh.
Context(x z:state 64 HostMemory.HostMemory)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya9 z ev rec) (Floor:w2n YG<=w2n bs).
Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>Ylc bs pl rows n bo arr tx log buf msg fence first y).
Lemma YgZn:Tables x ->Ykw x bs pl rows n bo arr tx log builder msg fence first ev ->Tables z/\Ykw z bs pl rows n bo arr tx log builder msg fence first ev/\ Ycb x z bs tx msg fence first/\YmS x z ev msg.
Proof.
intros(Ix&Order&Stg&Cr) (a&b&Linked).
destruct(YCH x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h&old&fresh&warm&L&_).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(fresh_layout x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(fresh_domain _ _ _ _ Out)as D;pose proof(fresh_byte _ _ _ _ Out)as B.
pose proof(fresh_globals _ _ _ _ Out)as G.
pose proof(fresh_span _ _ _ _ Out)as Span.
pose proof(fresh_new _ _ _ _ Out)as P.
assert(Foot:YgDQ x z ev rec hp(Yi1 bs tx msg((old++fresh)++warm))).
{ eapply YgZk;eassumption. }
destruct(YgDZ x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm(conj L Ix)Linked D B Foot)as((_&It) &Link).
pose proof L as(H&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+apply(Yic x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+assert(Post:forall spec,List.In spec tx_rows ->Ygp x tx spec ->Ygp z tx spec).
{ intros spec I(q&row&Q&Slot&Row).
pose proof(Ydo x hp q H Q)as E;subst q.
destruct(Ybv x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(Ydeo x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B(fun c C=>Keep c(Ydeq bs tx msg old fresh warm c C)))as((_&Slt) &R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+exact(Y3x x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P(fresh_aligned _ _ _ _ Out)Span(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))D B Keep).
+split.
*apply Keep;right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros c High;apply(fresh_high _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qbct.
Module Qbcu.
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
Import Qlu Qbcs QTg Qbcr Qbct QbX9 Q9A QbZ QE5 Qan Qap QaE Qct QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YgZo x z hp stop:fresh_output x z hp stop ->Live x ->Ycb x z bs tx msg fence first/\Live z.
Proof.
intros Out(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga).
destruct(YgZh x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ&Bz&Az&Wz).
assert(St:Ya9 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(YgZn x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)as(Tz&Lz&Res&Fields).
split;[exact Res|].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(Yrd s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(YrG s x z ev msg Target Fields))).
split.
+intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor address lo L Before After(Rows L Seed)).
+destruct Layout as(ws&item&L&Work&_&_&_&C&_).
intros w q key K.
exact(YgZm x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb Work C w q key K(Cache w q key K)).
Qed.
End Prefix.
End Qbcu.
Module Qbcv.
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
Import Qbt QCm Qbae Q26 Qbcu Q9A Qbca Qbcn QE5 Qas QT QU Qaw Qan Qap Qah QaE QQ Qba Qda Qac Qai QRS QJ Qaj Qfv QY Qnc QaR QN Qkc Qu2 QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YgZp input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in Held en ->C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Held z/\C z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
destruct(Yd8B input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qda.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 e bs tx msg fence first owns)by(exact(Yji en e _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YVb e bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
destruct(YgZM input ctxt s0 k sys e y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys ReadSite U P Time Sponge Before After Fr Fit Clear Layout Order K Tk Bk Lx Get0)as(Res&High&Mid).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(hp&old&fresh&warm&Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZj start sys y(set_var(strlit "a")result(set_locals(locals en)y))last z main hp ret M0(Qaw.Yaa _ _ _ D)Sys Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
destruct(YgZo o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a(proj1(proj2(proj2 Clear)))Fr Fit Sponge Before After start kb Layout y z hp stop Out Mid)as(Keep&End).
split;[exists owns;exact(conj(Keep owns(Res owns Rx))Own)|].
split;[exact End|].
pose proof Live as(((_&Cell) &_) &_).
destruct(Yft en ev rec(proj1 Cell))as(sp&_&Low&Cap).
intros q Bound;rewrite HighK by lia;exact(High q Bound).
Qed.
End Qbcv.
Module Qbcw.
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
Import QCm Q9A Qbca Qbcv QE5 Qas QT QU Qan Qap Qah QaE QQ Qba QYW Qac Qai QJ Qab Qaj Qfv QY QaR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YgZq input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgZp input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj High(conj Tail Frame)))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhE mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
Qed.
End Qbcw.
Module Qbcx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QSI QFY QT QU Qkq QVx QQ Qf2 Qbc QJ Qab QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma YgZr:YIm=DecCall(strlit "deployable")One(strlit "account_deployable")YnJ gc_t2.
Proof. reflexivity. Qed.
Theorem YgZs(s t:S)r ca:mapped s ->Ya s(strlit "contract_address")ca -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YIm,s)=(r,t) ->exists ls z val last,let en:=set_locals ls(dec_clock s)in let post:=set_var(strlit "deployable")val(set_locals(locals s)z)in reached YIm s(Yh guestFn_account_deployable)en/\ Ya en(strlit "addr")ca/\ evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),z) /\ reached YIm s gc_t2 post/\Ya post(strlit "contract_address")ca/\ evaluate(gc_t2,post)=(r,last) /\Yj t=Yj last.
Proof.
intros M Key Flow Bind;rewrite YgZr in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "account_deployable")YnJ b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=One/\shape_of val=rt/\ evaluate(gc_t2,set_var(strlit "deployable")val(set_locals(locals s)z))=(r,last) /\ Yj t=Yj last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[YnJ extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QVx.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QVx.YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeU(strlit "account_deployable")=true)by(vm_compute;reflexivity).
exact(YjH(b,set_locals ls(dec_clock s))(proj1 M)(YsZ s _ YnJ b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qbcx.
Module Qbcy.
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
Import QCm Qbcq QFf QWa Qbcw Qbcx QbcG Q9A Qbca QEF QE5 Qas QZ QT QU Qkq Qb1 Qan Qap QaE QQ Qba QYW Qac Qai QJ Qab QY QaR QN QG Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgZt(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YgZu input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgZe s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->YgZt post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgZs w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgZq input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YUd w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qbcy.
Module Qbcz.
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
Import Qbce Qas QZ QT QU Qrz QQ Qab Qnu QaJ QaR QN Qau Qat QzD.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YD b len a ->memory y a=memory x a) ->P x ->P y.
Theorem YgZv(x y:S)addr val:RM x ->mapped x ->Yfp x bs 72 20 addr ->Ya x(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->Own x/\P x ->Own y/\P y.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Yp7 x y bs(Yo row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgZA bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem YgZw {F}(s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall O:word 64->N->Prop,Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first O/\forall base,frozen O base s t.
Proof.
intros M R Q A Run O T BsR TxR MsgR.
refine(YgZv bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR(fun y=>forall base,frozen O base s y)_ s t key ret R M Q A Run(conj T(fun _ _ _=>eq_refl))).
intros x y W I base;exact(frozen_owned O base s x y W(I base)).
Qed.
End Qbcz.
Module Qbd0.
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
Import QaD Qbcz Qb9V QT QU Qb9a QDW Qve QQ QaS Qcw Qnu QaJ QN Qau QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YgZx {F}(s t:state 64 F)low ret:code s=Yi ->YaJ low(globals s) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;refine(Yie _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.
Theorem YgZy(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first L:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yv0 t bs pl rows n bo arr tx log builder msg fence first L/\ frozen(YIv(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros M RM Q A Run Ext.
pose proof(proj1 M)as Code.
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgZw s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Own&All).
pose proof(All bs)as Keep.
destruct(Yg84 s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as(Post&_).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(YgZx s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YD in Cell;lia.
Qed.
End Qbd0.
Module Qbd1.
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
Import Qhr Qml QcD Qju Qbd0 Qbcz QT Qag QU QQ Qp9 Qnu QaJ QN Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgZz(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first ws item kb:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M RM Q A Run Prefix.
pose proof(proj1 M)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgZw s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post&All).
pose proof(All ws)as Keep.
destruct(Yg84 s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as((stop&_&_&_&Ptr&A1&Cap&_) &_).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&_).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A1(conj Cap(conj Low _)))).
destruct(YgZx s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_record_pre_state_read,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
End Qbd1.
Module Qbd2.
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
Import Qx1 QaD Qbcz QajU QbA1 Qb2 QT QU Qaa Qap Qajt Qf8 QdJ QQ QeU QgY QBp Qbv Qnu QaJ QN Qau Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yga0(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yd5 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Q A Run(_&Cache&Ac&_).
set(buf:=YE bs).
pose proof(Ydbz s t bs pl rows n bo arr tx log builder msg fence first ret R Ac M Run)as Ay.
pose proof(YdaJ s t bs pl rows n bo arr tx log builder msg fence first buf ret R Cache M Run)as Cy.
destruct(Yg84 s t bs pl rows n bo arr tx log builder msg fence first key ret M R Q A Run)as(Rt&hp&r&H&Slot&Row&Size&_).
split;[exact Rt|split;[exact Cy|split;[exact Ay|exists hp,r;auto]]].
Qed.
Theorem Yga1(en t:state 64 HostMemory.HostMemory)target rv child bs pl rows n bo arr tx log builder msg fence first rowA rowB:mapped en ->Yff en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yfp en bs 72 20 target ->YH child ->Ydk en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydk t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros M(Ix&Handles)Key Bk Fr(_& (floor&Rows) &Links)Run.
pose proof(proj1 Ix)as R.
pose proof(Yga0 en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run Ix)as It.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(YgZw en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run O R BsR TxR MsgR)as(_&All).
pose proof(All bs)as Keep.
destruct(YGI en bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB R Rows(proj1 Links)(proj2 Links))as(h&H&_&_&Reb).
pose proof(YdBl en t bs pl rows n bo arr tx log builder msg fence first h child rowA rowB target rv M R H Fr Reb(proj1 Links)(proj2 Links)Key Run)as New.
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qajt.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F&B&Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exists rowA,rowB;split;[exact(proj1 It)|split;[exists h;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(Yf4A en t bs pl rows n bo arr tx log builder msg fence first rv R M Run).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
unfold Ybi;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qbd2.
Module Qbd3.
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
Import Qbd0 Qb9k Qb9Z QT Qa4 QU Qb9a Qwr Qvo QaE QnT QQ Qij Qnu QaJ QN Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yga2 {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_record_pre_state_read,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbU _ _(@Yoh F key) (Yh guestFn_record_pre_state_read)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem Yga3(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M RM Q A Run Before After Rows.
pose proof(proj1 M)as Code.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof RM as(hp&_&_&_&H&_).
pose proof(Yf3q s t bs tx msg fence first _ hp ret RM M Run H)as Mutable.
destruct(YgZy s t key ret bs pl rows n bo arr tx log builder msg fence first L M RM Q A Run Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(YgZx s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Ydo t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yga2 s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YD in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YD in Cell;lia|].
exists log,YP;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YD in Cell;lia.
Qed.
End Qbd3.
Module Qbd4.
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
Import QaD Qlu QCm Qbd1 Qbd0 Qbcz Qbd2 Qbd3 QbYv QbX9 Q9A QbZ QbZE QbA1 QbA7 Qas QZ QT QU Qaa Qap QaE QQ QkM Qnu QaJ QN Qkc QsA QdU Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yga4(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ycb s t bs tx msg fence first.
Proof.
intros M RM Q A Run X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
apply(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YgZw s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)).
Qed.
Theorem deploy_mark(en z:state 64 HostMemory.HostMemory)ret o ev rec a bs pl rows n bo arr tx log buf address msg fence first lo target:let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in mapped en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->Ya en(strlit "addr")target ->Yfp en bs 72 20 target ->C en ->evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return ret),z) ->Ycb en z bs tx msg fence first/\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros builder C M Before After Fr Fit Clear Addr Kb(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yga1 en z target ret ev bs pl rows n bo arr tx log builder msg fence first aa ak M Ix Addr Kb Fr Linked Run)as(Iz&aa' &ak' &Lz).
pose proof(Yga4 en z target ret bs pl rows n bo arr tx log builder msg fence first M RM Kb Addr Run)as Own.
assert(R:Yfz en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;apply(Yf4A en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run).
change(w2n Yy)with scratchStart;lia. }
destruct(proj2(YgRA bs pl rows n bo arr tx log builder msg fence first en z ret RM(proj1(proj1 Iz))M Run)Ord Links)as(W&Rest).
split;[exact Own|split;[exact High|]].
pose proof(proj1(Yf4f en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run))as Keep.
assert(Keys:forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals en)k).
{ intros k I;apply Keep;unfold Yx7;cbn[List.map List.In];destruct I as[->|[->|[->| ->]]];tauto. }
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Keep by(unfold Yx7;cbn[List.map List.In];tauto);exact Sp. }
split.
- split.
+split;[exact(Yrd o en z _ _ _ _ _ Reg R)|].
refine(YgRv en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(YrG o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
*intros L I;exact(Yga3 en z target ret bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L M RM Kb Addr Run Before After(Rows L I)).
*intros ws item key I.
exact(YgZz en z target ret bs pl rows n bo arr tx log builder msg fence first ws item key M RM Kb Addr Run(Cache _ _ _ I)).
- split.
+refine(YjP en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yl;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold Yn8 in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YgZx en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yn in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qbd4.
Module Qbd5.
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
Import QCr QDJ QT Qag QaMx Qzx Qaw Qav Qan Qah QaQ QaN4 QAl Qbs QaV QaY Qfe QgF QQ QZJ Qc1 Qai QarB Qaf QgV Qaq QJ Qmx QbG QY QN QaMy QG Qb48 Qae Qak QhI QarC Qad QDB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation root_tail:=(match root_read with DecCall _ _ _ _ q=>q|_=>panLang.Skip end).
Lemma Yga5 {F}(s u:state 64 F):code s=Yi ->reached root_read s Yw0 u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(Yeom YJK YcOe s u Yw0(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya3 _ _ _ _ Visit)as[(Bad&_)|(q&v&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]root_tail)s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Ydyp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(Ydym _ _ _(proj1 predecode_key_checks)_ _ _ _(YX0 _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YcOe C Tail eq_refl)C(proj2 predecode_key_checks)).
- pose proof(YaR _ _(proj1 decoder_spine_checks)root_tail _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as Bad;discriminate Bad.
Qed.
Theorem Yga6 {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->reached root_read en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(Yeoq en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Ybpp _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn9 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YbqF start s M Base All)as(out&Out&Fit).
destruct(YbqH start s YMO M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybq9=Some vs)in A;cbn[Ybq9 extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybnf entry t YcZ YcY out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YzR,YiR,Yok;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
Theorem Yga7 input ctxt s0 k st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root_read st ->scratchStart<=w2n addr ->Yn st base ->w2n base<=w2n Yy ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(root_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YFt st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold Yeov in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+refine(Yga6 start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yjx addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPv start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Yxt _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yeot start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcPI(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(Yga5 st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcPH(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcPS start u field_state Yw0 xs _ ls rt i e val(proj1 M) (YXh input ctxt s0 k D)All Here Enter Seen Read). }
unfold YnW in*;rewrite(YcPK start u t Yw0 xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaf YaF Yeoy(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as G.
apply(Yep1 st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qbd5.
Module Qbd6.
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
Import QaD QcD Qju QbTG QbTH QbTI QbX9 QO0 QEF QbZ Qas QZ Qwr Qvo Qaa Qap QFc QaG QbD QaE QnT Qfp Qakx QmL Qlb QUO QeR Qp9 Qct Qbv Qbh QN Qau QaT Qae QdB QbE Qkg Qa0 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yga8:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Local Ltac window_key:=unfold Yga8;cbn[List.map List.In];tauto.
Record window_output {F}(x z:state 64 F)(hp stop low rec:word 64):Prop:={
window_old:Yn x hp;window_new:Yn z stop;window_aligned:aligned 3 stop;window_span:w2n hp<=w2n stop<=w2n Yy;window_globals:forall k,List.In k Yga8 ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;window_domain:memaddrs z=memaddrs x;window_byte:be z=be x;window_low:forall a,w2n low<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;window_high:forall a,w2n rec<=w2n a ->memory z a=memory x a }.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma Yga9 i:i<=232 ->Yl z ev i=Yl x ev i.
Proof.
intros Bound;unfold Yl;apply(window_high _ _ _ _ _ _ Out).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgaA(s:state 64 F):forall a,w2n rec<=w2n a ->cellP x ev rec a(memory s a) ->Yad x ev ->YZ x ->cellP z ev rec a(memory s a) /\Yad z ev/\YZ z/\record_words x z rec.
Proof.
intros a LevelA(Stack&Bank&Cell)Buffer(h&fp&sp& (H&Fp&Sp) &L&_&A&B&C&_&Al&Als).
pose proof(Ydo x hp h(window_old _ _ _ _ _ _ Out)H)as Eq;subst h.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V&R&_) &_&e&r&E&T&_&Low&_).
unfold YF in V,E;rewrite R in T;now injection T as<-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply(window_high _ _ _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];window_key. }
split.
- split;[exact(YKu x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !Yga9 by lia;exact(Bank b cap)|].
rewrite<-Cell;exact(High a LevelA).
- split.
+unfold Yad,load_table in Buffer|-*;pose proof Yga9 as Slots;unfold Yl in Slots;rewrite !Slots by lia.
rewrite G by window_key;exact Buffer.
+split.
*exists stop,fp,sp;split.
-- unfold YaH;rewrite(G(strlit "frame_mem_ptr")ltac:(window_key)),(G(strlit "scratch_ptr")ltac:(window_key)).
exact(conj(window_new _ _ _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(window_span _ _ _ _ _ _ Out)as Span;change(w2n Yy)with scratchStart in Span.
exact(conj(N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(window_aligned _ _ _ _ _ _ Out)(conj Al Als))))))).
*intros i I;unfold Yl;apply High;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya9 z ev rec) (Floor:w2n low<=w2n bs).
Lemma YgaB(Q:word 64->Prop): (forall a,Q a ->memory z a=memory x a) ->YgDQ x z ev rec hp Q.
Proof.
intros Keep.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
refine(conj St(conj(G(strlit "bs")ltac:(window_key))(conj(G(strlit "ts")ltac:(window_key))(conj Keep(conj _ _))))).
- intros i I;apply(Yga9 x z hp stop ev rec low Out Fr Gap);lia.
- exists stop;exact(conj(window_new _ _ _ _ _ _ Out)(conj(window_aligned _ _ _ _ _ _ Out)(window_span _ _ _ _ _ _ Out))).
Qed.
Lemma YgaC old fresh warm:Yhe x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(window_low _ _ _ _ _ _ Out a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
Lemma window_rows address lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbN z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(Ydo x hp h(window_old _ _ _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(YgDe x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L Rows Lay After(window_domain _ _ _ _ _ _ Out)(window_byte _ _ _ _ _ _ Out)_(YgaB _ _)).
- intros k I;apply(window_globals _ _ _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];unfold journal_key;window_key.
- pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];apply(window_low _ _ _ _ _ _ Out);try solve[unfold YD in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcE x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YD in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(St:Ya9 z ev rec) (Floor:w2n low<=w2n bs).
Lemma YgaD ws item kb:w2n low<=w2n ws ->YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low((h&H&_&_&Base&Ready) &Clear&Buf&q&old&fresh&warm&L&Sep).
pose proof(Ydo x hp h(window_old _ _ _ _ _ _ Out)H)as E;subst h.
pose proof(Ydo x hp q(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yjd x z hp stop ws item Ready(proj1 Span) (G(strlit "ws")ltac:(window_key))D B _).
intros b len a R C.
destruct(Yl7 x hp ws item Base Ready b len R)as(_&_&End).
unfold YD in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YuG x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span(G(strlit "bs")ltac:(window_key))(G(strlit "ts")ltac:(window_key))D B _).
intros a A;exact(Mem a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.
End Fresh.
Section Fresh.
Context(x z:state 64 HostMemory.HostMemory)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya9 z ev rec) (Floor:w2n low<=w2n bs).
Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>Ylc bs pl rows n bo arr tx log buf msg fence first y).
Lemma YgaE:Tables x ->Ykw x bs pl rows n bo arr tx log builder msg fence first ev ->Tables z/\Ykw z bs pl rows n bo arr tx log builder msg fence first ev/\ Ycb x z bs tx msg fence first/\YmS x z ev msg.
Proof.
intros(Ix&Order&Stg&Cr) (a&b&Linked).
destruct(YCH x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h&old&fresh&warm&L&_).
pose proof(Ydo x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(YgaC x z hp stop rec low bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(window_domain _ _ _ _ _ _ Out)as D;pose proof(window_byte _ _ _ _ _ _ Out)as B.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
pose proof(window_span _ _ _ _ _ _ Out)as Span.
pose proof(window_new _ _ _ _ _ _ Out)as P.
assert(Foot:YgDQ x z ev rec hp(Yi1 bs tx msg((old++fresh)++warm))).
{ eapply YgaB;eassumption. }
destruct(YgDZ x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm(conj L Ix)Linked D B Foot)as((_&It) &Link).
pose proof L as(H&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+apply(Yic x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+assert(Post:forall spec,List.In spec tx_rows ->Ygp x tx spec ->Ygp z tx spec).
{ intros spec I(q&row&Q&Slot&Row).
pose proof(Ydo x hp q H Q)as E;subst q.
destruct(Ybv x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(Ydeo x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B(fun c C=>Keep c(Ydeq bs tx msg old fresh warm c C)))as((_&Slt) &R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+exact(Y3x x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P(window_aligned _ _ _ _ _ _ Out)Span(G(strlit "bs")ltac:(window_key)) (G(strlit "ts")ltac:(window_key))D B Keep).
+split.
*apply Keep;right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros c High;apply(window_high _ _ _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qbd6.
Module Qbd7.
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
Import Qbq Qbd5 Qbd6 Qci QT Qa4 Qaw QLr Qan Qc6 Qah Qex QhB QQ Qc1 Qac Qai Qij Qaf Qaq QJ Qcw QD5 QN QG Qb48 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Example sr_scratch_check:arena_check Ydca(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgaF {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YdcZ YdcX(YdcY sp))as Env.
exact(Yqo _(YXT sp)_ Env _ sr_scratch_check s t _ M Sp Run Logic.I).
Qed.
Definition YgaG:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Example root_keys_check:List.forallb(fun k=>call_global_check k(enabled(YHB k))root_read)YgaG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgaH input ctxt initial k en last lower(bs hp nib sp rec:word 64)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yn en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yy ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->exists next,window_output en last hp next bs rec.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room&Hi)Sponge Nib Below Run LowSp Le Sp.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YFt en last a ret Code);[|exact Run].
exact(YFE input ctxt initial k en last hp nib a lower ret D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yie root_read en last(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Init:YgZ en).
{ exists hp;split;[exact Ptr|unfold Yt2].
assert(Source:sourceBase<=w2n YG)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(YxZ QG.entry_call start 0(proj1 Map)Base(Yxd start Map Base)(root_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Init)as(other&PtrAfter&_&_&Align).
unfold Yn in H;rewrite H in PtrAfter;injection PtrAfter as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exists next;constructor;try assumption.
- intros name I.
assert(Cases:List.In name YgaG \/name=strlit "scratch_ptr").
{ unfold Yga8 in I;unfold YgaG;cbn[List.map List.In]in I|-*;intuition congruence. }
destruct Cases as[Key| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbU _ _(@Yoh _ name)root_read(All name Key)en last _ Code Run).
+rewrite Sp;exact(YgaF en last sp ret(path_mapped _ _ _ _ Map At)Sp Run).
- intros a Above;refine(Yga7 input ctxt initial k en last ret nib a hp sp lower D At ltac:(lia)Ptr Hi Sp ltac:(lia)Earlier Saved Low Nib _ Run).
change(w2n Yy)with scratchStart in Hi;lia.
Qed.
End Qbd7.
Module Qbd8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm Qe5 QbX9 Q9A QbZ Qbd7 QE5 Qbd6 QEU Qas QT Qan Qap QaE QnM Qai Qct QJ QaU QY QN Qkc QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem root_paid input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Ycb en z bs tx msg fence first/\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(ws&item&items&Work&_&Placed&_&Original&_).
pose proof(Yk9 o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(YjX input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgaH input ctxt s0 k en z lower ws hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
assert(Level:w2n rec<=w2n a)by exact(proj1(proj2(proj2 Clear))).
destruct(YgaA en z hp stop ev rec ws Out Fr Fit o a Level Cell Buf Ga)as(CellZ&Bz&Az&Wz).
assert(St:Ya9 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(YgaE en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor Tables Links)as(Tz&Lz&Res&Fields).
split;[exact Res|split;[exact(window_high _ _ _ _ _ _ Out)|]].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(Yrd o en z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(YrG o en z ev msg Target Fields))).
split.
+intros L Seed.
exact(window_rows en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor address lo L Before After(Rows L Seed)).
+intros w q key K.
destruct(live_cache_unique o ws item w q(proj1 Original)(proj1 K))as(-> & ->).
exact(YgaD en z hp stop rec ws bs pl rows n bo arr tx log buf msg fence first Out Floor ws item key(N.le_refl _) (Cache ws item key K)).
Qed.
End Qbd8.
Module Qbd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcw QT QU QsX Qbc QJ Qab Qfv QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma YgaI root(start s t:S)g e tail v:reached root start(Seq(If g(panLang.Return e)panLang.Skip)tail)s ->evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
destruct(negb _)eqn:Zero in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;destruct(eval s _)as[x|]in Run;try discriminate Run;destruct(_<=? 32)in Run;try discriminate Run;injection Run as _<-;left;reflexivity.
- right;split;[|exact Run].
eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity].
Qed.
Theorem YgaJ root(start s t:S)key v:reached root start deploy_checks s ->code s=Yi ->Ya s(strlit "addr")key ->evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->Yj t=Yj s \/exists x y rv,reached root start(Yh guestFn_account_has_storage)x/\ Yj x=Yj s/\Ya x(strlit "addr")key/\ evaluate(Yh guestFn_account_has_storage,x)=(Some(panSem.Return rv),y) /\ Yj t=Yj y.
Proof.
intros At C K Run.
cbn[deploy_checks Yh body guestFn_account_deployable]in At,Run.
destruct(YgaI _ _ _ _ _ _ _ _ At Run)as[Early|(Site&Rest)];[left;exact Early|].
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Rest)as(vs&b&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Frame&_).
assert(D:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YVr(set_locals ls(dec_clock s))mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(U:Ya u(strlit "addr")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YgaI _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next&Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Hs)as(args&pc&bindings&sh&rv&y&fin&Args&Look&To&Storage&_&End&Final&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite U in Args;injection Args as<-.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(Fn:FLOOKUP Yi(strlit "account_has_storage")=Some([(strlit "addr",One)],(Yh guestFn_account_has_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
right;eexists;exists y,rv;refine(conj To(conj Eq(conj eq_refl(conj Storage _)))).
rewrite Frame,Final.
lazymatch type of End with evaluate(?q,?st)=_=>exact(YFJ q eq_refl st fin _(eq_trans(evaluate_code_invariant _ _ _ _ Storage)Cu)End)end.
Qed.
End Qbd9.
Module QbdA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB QT QU Qvg Qbc QJ Qab Qfv Qbj QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition storage_guard(g h e:exp 64):=If g(If h(panLang.Return e)panLang.Skip)panLang.Skip.
Lemma YgaK(s t:S)g h e r:evaluate(storage_guard g h e,s)=(r,t) ->match r with None=>t=s|Some(panSem.Return _)=>Yj t=Yj s|_=>True end.
Proof.
unfold storage_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try(injection E as<- <-;exact I).
destruct(negb _)in E;[|injection E as<- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s h)as[[[u]| |]|];try(injection E as<- <-;exact I).
destruct(negb _)in E;[|injection E as<- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)in E;[destruct(_<=? 32)in E|];injection E as<- <-;first[reflexivity|exact I].
Qed.
Lemma YgaL root(start s t:S)g h e tail v:reached root start(Seq(storage_guard g h e)tail)s ->evaluate(Seq(storage_guard g h e)tail,s)=(Some(panSem.Return v),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_guard g h e,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;exact(YgaK _ _ _ _ _ _ G).
- pose proof(YgaK _ _ _ _ _ _ G)as Eq;change(u=s)in Eq;subst u.
right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.
Definition YgaM:=match Yh guestFn_account_has_storage with|DecCall _ _ _ _(Seq _(Seq _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Theorem YgaN root(start s t:S)key v:reached root start(Yh guestFn_account_has_storage)s ->code s=Yi ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_account_has_storage,s)=(Some(panSem.Return v),t) ->Yj t=Yj s \/exists x y,reached root start YgaM x/\Yj x=Yj s/\Ya x(strlit "addr")key/\ evaluate(YgaM,x)=(Some(panSem.Return v),y) /\Yj t=Yj y.
Proof.
intros At C K Run.
cbn[Yh body guestFn_account_has_storage]in At,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Frame&_).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Ysl(set_locals ls(dec_clock s))mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(U:Ya u(strlit "addr")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YgaL _ _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next&Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
lazymatch type of Hs with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Hs)as(x&Lookup&Rest)end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
destruct(Ydh u x(Some(strlit "m")) (strlit "htab_get")_ Lookup)as(pc&ll&sh&rv&y& (args&_&Look&_) &Read&Exit&Loc).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu D Look)as ->.
assert(Fx:Yj x=Yj s)by exact(eq_trans Exit(eq_trans(Ysl(set_locals ll(dec_clock u))y _ Cu Read)Eq)).
lazymatch type of Rest with evaluate(?q,_)=_=>assert(Reach:reached root start q x)by(eapply reached_child;[exact Next|apply seq_right_run;exact Lookup])end.
destruct(YgaL _ _ _ _ _ _ _ _ _ Reach Rest)as[Early|(Miss&Body)];[left;exact(eq_trans Frame(eq_trans Early Fx))|].
right;exists x,last;refine(conj Miss(conj Fx(conj _(conj Body Frame)))).
unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact U.
Qed.
End QbdA.
Module QbdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB Qbcw Qbd9 QbdA QT QU QsX Qbc QJ Qab Qfv Qbj QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition YgaO:=match YgaM with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YgaP root(start s t:S)v:reached root start YgaO s ->code s=Yi ->evaluate(YgaO,s)=(Some(panSem.Return v),t) ->exists x y rv,reached root start(Yh guestFn_ws_storage_root_of)x/\ Yj x=Yj s/\evaluate(Yh guestFn_ws_storage_root_of,x)=(Some(panSem.Return rv),y) /\ Yj t=Yj y.
Proof.
intros At C Run.
cbn[YgaO YgaM Yh body guestFn_account_has_storage]in At,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&Site&Get&_&Tail&Frame&_).
assert(D:FLOOKUP Yi(strlit "ws_account_has_storage")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_has_storage,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
assert(Fm:Yj t=Yj mid).
{ rewrite Frame;lazymatch type of Tail with evaluate(?q,?st)=_=>exact(YFJ q eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Get)C)Tail)end. }
cbn[Yh body guestFn_ws_account_has_storage]in Site,Get.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Get)as(args&pc&bindings&sh&rv&y&fin&Args&Look&To&Storage&Post&End&Final&_).
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists;exists y,rv;refine(conj To(conj eq_refl(conj Storage _))).
rewrite Fm,Final.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Post End)as(aa&bb&ll&rr&res&z&stop&_&Lookup&_&Compare&_&Rest&Exit&_).
assert(Cy:code y=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Storage)C).
assert(Eq:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Eq Lookup)as ->.
rewrite Exit;transitivity(Yj z).
- lazymatch type of Rest with evaluate(?q,?st)=_=>exact(YFJ q eq_refl st stop _(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Cy)Rest)end.
- lazymatch type of Compare with evaluate(_,?st)=_=>exact(YVr st z _ Cy Compare)end.
Qed.
Local Abbreviation mark_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem YgaQ root(start s t:S)key v:reached root start deploy_checks s ->code s=Yi ->Ya s(strlit "addr")key ->evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->Yj t=Yj s \/exists x y a b r q,reached root start(Yh guestFn_record_pre_state_read)x/\ Yj x=Yj s/\Ya x(strlit "addr")key/\ evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return r),y) /\ reached root start(Yh guestFn_ws_storage_root_of)a/\ Yj a=Yj y/\ evaluate(Yh guestFn_ws_storage_root_of,a)=(Some(panSem.Return q),b) /\ Yj t=Yj b.
Proof.
intros At C K Run.
destruct(YgaJ _ _ _ _ _ _ At C K Run)as[Same|(u&z&rv&To&Eu&Ku&Lookup&Ez)];[now left|].
assert(Cu:code u=Yi)by exact(eq_trans(f_equal(@code 64 HostMemory.HostMemory)Eu)C).
destruct(YgaN _ _ _ _ _ _ To Cu Ku Lookup)as[Same|(m&n&Site&Em&Km&Miss&En)].
{ left;exact(eq_trans Ez(eq_trans Same Eu)). }
change(reached root start(Seq mark_call YgaO)m)in Site.
destruct(YaG mark_call YgaO m n rv eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start YgaO before)by(eapply reached_child;[exact Site|apply seq_right_run;exact Mark]).
assert(Cm:code m=Yi)by exact(eq_trans(f_equal(@code 64 HostMemory.HostMemory)Em)Cu).
destruct(YgaP _ _ _ _ _ Visit(eq_trans(evaluate_code_invariant _ _ _ _ Mark)Cm)End)as(a&b&q&Hit&Start&Body&Exit).
destruct(Ydh m before None _ _ Mark)as(pc&l&sh&r&y& (vs&Args&LookupM&Tick) &Write&Out&Loc).
assert(Enter:QJ.entry_call m(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite Km in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in LookupM;rewrite Cm,Fn in LookupM;destruct(_&&_)%bool in LookupM;[injection LookupM as<- <- <-|discriminate LookupM].
lazymatch type of Write with evaluate(_,?x)=_=>right;exists x,y,a,b,r,q end.
refine(conj _(conj(eq_trans Em Eu)(conj eq_refl(conj Write(conj Hit(conj(eq_trans Start Out)(conj Body(eq_trans Ez(eq_trans En Exit))))))))).
eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|eapply called_run;exact Enter].
Qed.
End QbdB.
Module QbdC.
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
Import QCm Qbcy Qbcq QFf QWa Qbae Qbd4 QbcG Q9A Qbca QEF Qbd8 QE5 QbdB Qas QZ QT QU Qkq Qb1 Qan Qap QaE QQ QYW Qac Qai QJ Qab Qaj QY QaR QN QG Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgaR(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YgaS input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca ->YgZt s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->YgaR post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Keep).
refine(conj(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhE a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La&Ra&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YUd x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QbdC.
Module QXZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHf QbZ1 QcA Qji QT QaM QQ Qbc QJ Qab Qaj QN QSe.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6b QbFY QVx Qkq QGj Qac Qak QBv.
Definition creation_args second:=if second:bool then YfYh else create_args.
Definition YEp second:=DecCall(strlit "started")One(strlit "generic_create")(creation_args second)QGj.after_started.
Definition creation_body second:=Yh(if second:bool then guestFn_op_create2 else guestFn_op_create).
Definition Y47(u en mid t:S)r:= (exists ex,r=Some(Exception(strlit "EvmErr")ex) /\ evaluate(Yby,en)=(r,mid) /\Yj t=Yj mid) \/ (exists v w,evaluate(Yby,en)=(Some(panSem.Return v),mid) /\ evaluate(QGj.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,w) /\ Yj t=Yj w).
Definition creation_trace(h t:S)second(r:option(result 64)):Prop:= (exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/exists pre u ls rt mid,evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u/\ caller_path YjM(YEp second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt/\ reached(creation_body second)h Yby(set_locals ls(dec_clock u)) /\ Y47 u(set_locals ls(dec_clock u))mid t r.
Lemma YRt(h t:S)second r:mapped h -> (exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(creation_body second,h)=(r,t) ->creation_trace h t second r.
Proof.
intros M Shape Run;unfold creation_trace.
set(target:=YEp second).
assert(Cut:prefix_target YjM[] (creation_body second)=Some target)by(destruct second;[exact create2_cut|exact create_cut]).
enough((exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/exists u last,caller_path YjM target u(creation_body second)h/\ reached(creation_body second)h target u/\evaluate(target,u)=(r,last))as[Early|(u&last&Path&Site&Bind)];[now left| |].
- right;destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
unfold target,YEp in Bind,Site.
assert(Body:forall b ls rt,QJ.entry_call u(strlit "generic_create")(creation_args second)b ls rt ->b=Yby).
{ intros b ls rt(vs&_&Look&_);exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)YfYW Look). }
destruct Shape as[(v& ->)|(ex& ->)].
+destruct(QVx.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&mid&val&w&E&G&_&_&Tail&SF).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
*exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
*right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
+destruct(QVx.YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&mid&E&Cases).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
*exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
*destruct Cases as[(G&SF)|(val&w&G&_&_&Tail&SF)].
-- left;exists ex;exact(conj eq_refl(conj G(eq_trans Exit SF))).
-- right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End QXZ.
Module QbdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYy QEF QbcH QL7 QbYx QBV QT Qap Qcf Qfp QtB QjM Qfx QJ QN QSr QbFW.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QBv.
  Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=match args with|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32") |[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address") |[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address") |_=>false end.
Definition output_pair k size f args tail:prog 64:=DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).
Definition YgaT second f:= (YsO f&&negb(Ydz Yh4 f)) ||YfYX f|| (bool_decide(f=strlit "extend_memory") ||(negb second&&bool_decide(f=strlit "get_account"))).
Fixpoint pair_store second(fuel:nat) (q:prog 64):bool:=Yns q||match fuel,q with|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>bool_decide(g=strlit "alloc") &&fills_output k size f args&&Yjk(pair_store second n)(effect_function(YgaT second)5)tail|_,_=>false end.
Lemma YgaU second:Yjk(pair_store second 2)(effect_function(YgaT second)5)(creation_prefix second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma YgaV second n q:pair_store second n q=true ->Yns q=false ->exists fuel k size f args tail,n=S fuel/\q=output_pair k size f args tail/\ fills_output k size f args=true/\ Yjk(pair_store second fuel)(effect_function(YgaT second)5)tail=true.
Proof.
destruct n as[|n];cbn[pair_store];intros H Off;rewrite Off in H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End QbdD.
Module QbdE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbYy QEF QbcH QL7 QbYx QBV QT QdX Qap Qbl QbD Qfp QQ Qfx Qac Qaq QJ QbK Qaj QN Qar QSr QbFW QBv QbdD QY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qmv Qli.
Definition YOB:=mark_bind "ca" "alloc".
Definition creation_cut(early second:bool):=if early then before_mark YOB(creation_prefix second)else creation_prefix second.
Lemma YgaW early second:Yjk(pair_store second 2)(effect_function(YgaT second)5)(creation_cut early second)=true.
Proof. destruct early;[destruct second;vm_compute;reflexivity|apply YgaU]. Qed.
Lemma YgaX {F} early second(h en:state 64 F)f args:reached(creation_cut early second)h(panLang.Call(Some(None,None))f args)en ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en.
Proof.
destruct early;[|auto];unfold creation_cut.
remember(panLang.Call(Some(None,None))f args)as q eqn:E.
intro R.
assert(Images:exists site,reached(creation_prefix second)h site en/\YeEO YOB site q).
{ clear E;induction R as[|a v b t At(site&Path&Rel)Step].
- exists(creation_prefix second);split;[constructor|right;reflexivity].
- destruct(YeEP _ _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
subst q;destruct Images as(site&A& [Eq|Eq]);[now rewrite<-Eq|].
destruct site;cbn[before_mark]in Eq;try match type of Eq with context[if ?test then _ else _]=>destruct test in Eq end;try discriminate;rewrite Eq;exact A.
Qed.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Definition Y3T(root:prog 64)(h:state 64 F)(R:state 64 F->Prop):Prop:=forall k size f args tail,fills_output k size f args=true -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->R x ->R z) ->Yez root h R tail ->Yez root h R(output_pair k size f args tail).
Lemma YgaY(h:state 64 F)early second:mapped h -> (forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YJ site f args ->YcR(creation_cut early second)h Inv site f args) ->Y3T(creation_cut early second)h Inv ->Yez(creation_cut early second)h Inv(creation_cut early second).
Proof.
intros M Writers Pair.
enough(Scan:forall n q,Yjk(pair_store second n)(effect_function(YgaT second)5)q=true ->Yez(creation_cut early second)h Inv q)by exact(Scan _ _(YgaW early second)).
intros n;induction n as[|n IH].
all:intros q Check e r y At Ie Run Flow.
all:refine(YgYM o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ _(fun f=>negb second&&bool_decide(f=strlit "get_account"))_ r Check _(path_mapped _ _ _ _ M At)_ _ Ie Run Flow).
all:try solve[intros f B;unfold YgaT in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]]; [left;apply andb_true_iff in Core;exact(proj1 Core) |right;left;unfold YfYX in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z(reached_trans _ _ _ _ _ _ At Visit));unfold YgaT in B;destruct W as[W|Extra]; [rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R]; [unfold YfYX in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]] |];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YgaV _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YgaV _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z(reached_trans _ _ _ _ _ _ At Visit)).
Qed.
End Prefix.
End QbdE.
Module QbdF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcU QXZ QbcX QbcT Q6Z QU Qkq Q4s Qbg Qb3w QaY Q6b QaM Qbc QJ QN Qaeh.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import alist.
Import extra.
Lemma YgaZ(u:S)second ls rt key:code u=Yi ->Ya u(strlit "ca")key ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->Ya(set_locals ls(dec_clock u))(strlit "contract_address")key.
Proof.
intros C K(vs&A&Look&_).
assert(Args:creation_args second=List.map(fun k=>Var Local(strlit k))["endowment";"ca";"s";"n"])by(destruct second;reflexivity).
rewrite Args in A;cbn[List.map extra.OPT_MMAP eval]in A;rewrite K in A.
destruct(FLOOKUP(locals u)(strlit "endowment"))as[v|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "s"))as[a|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "n"))as[b|]in A;[|discriminate A].
injection A as<-.
unfold lookup_code in Look;rewrite C,YfYW in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ygaa(en x z:S)val key:caller_path account_mark sender_site x Yby en ->Ya en(strlit "contract_address")key ->Ya(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")key.
Proof.
intros Path K;rewrite YgYd in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdIM _ _ _ _ _ Guard)as ->.
destruct(YYu _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YYu _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&_&P2).
destruct(Qb3w.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YYu _ _ _ _ _ _ _ _ P3 eq_refl)as(m&_&P4).
destruct(YYu _ _ _ _ _ _ _ _ P4 eq_refl)as(v&_&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
apply Yat;[discriminate|].
change(Ya x(strlit "contract_address")key);rewrite X.
do 2(apply Yat;[discriminate|]).
rewrite creation_set_retdata_shape in Clear.
unfold Ya;rewrite(Yil _ _ _ _ Clear).
do 2(apply Yat;[discriminate|]);exact K.
Qed.
End QbdF.
Module QbdG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXZ QU Qb1c Qmv Q6b QaM QQ Qbc Qac QJ QN Qae QTd Qad QbdE QbcU QbdF Qkq QLV QbcT Qab Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition YYr second:=match first_mark YOB(creation_body second)with Some p=>p|_=>panLang.Skip end.
Lemma Ygab second:first_mark(fun p=>YjM p||YOB p)(creation_body second)=Some(YYr second) /\ YOB(YEp second)=false/\YOB(YYr second)=true/\ YYr second=DecCall(strlit "ca")One(strlit "alloc")[panLang.Const(n2w 24)](Yek5(YYr second)) /\ spine_keeps(strlit "ca")YjM(Yek5(YYr second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.
Theorem Ygac(h u:S)second:mapped h ->caller_path YjM(YEp second)u(creation_body second)h ->exists x z ca,caller_path(fun p=>YjM p||YOB p)(YYr second)x(creation_body second)h/\Yn x ca/\ memory z=memory x/\Yn z(Yac ca(n2w 24)) /\ (w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yac ca(n2w 24))) /\ w2n(Yac ca(n2w 24))<=w2n Yy/\ caller_path YjM(YEp second)u(Yek5(YYr second)) (set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)) /\Ya u(strlit "ca")ca/\ reached(creation_body second)h(Yek5(YYr second)) (set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)).
Proof.
intros M P;destruct(Ygab second)as(First&Different&Marked&Shape&Keep).
destruct(Yek8 YjM YOB _ _ _ _ P)as[L|(nd&x&_&To&Rest)].
{ pose proof(YefY _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(YefY _ _ _ _ _ To)as F;rewrite First in F;injection F as<-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof R as Site;rewrite Shape in Rest,Site.
inversion Rest as[Mk| | |k sh f args q s pc ls rt v z Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(YejW x z _ _ _ _ _(proj1 Mx)Enter Ev)as(ca&nb&Hp&Av& -> &Mem&_&_&_&_&Hn&Room&Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
exists x,z,ca;refine(conj To(conj Hp(conj Mem(conj Hn(conj Room(conj Lim(conj Path _))))))).
split.
2:{ exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Enter Ev S1 eq_refl)). }
unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Path Keep);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ygad second:before_mark(fun p=>YjM p||YOB p)(creation_body second)=creation_cut true second.
Proof. destruct second;reflexivity. Qed.
Theorem Ygae(h u x z:S)second ls rt val:mapped h ->caller_path YjM(YEp second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->caller_path account_mark QbcU.sender_site x Yby(set_locals ls(dec_clock u)) ->exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\Yn prior ca/\ (w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yac ca(n2w 24))) /\ w2n(Yac ca(n2w 24))<=w2n Yy/\ Ya(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")ca.
Proof.
intros M Path Enter Sender.
destruct(Ygac h u second M Path)as(a&b&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(YBE _ _ _ _ _ To)as(prior&E&Frame).
rewrite Ygad in E.
exists prior,ca;refine(conj E(conj _(conj Room(conj Limit _)))).
- unfold Yn;rewrite(f_equal globals Frame:globals prior=globals a);exact Hp.
- exact(Ygaa _ _ _ _ _ Sender(YgaZ u second ls rt ca(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path)))LocalKey Enter)).
Qed.
End QbdG.
Module QbdH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QbcG QbcH Qgu QT Qb1 Qap QGj Qbo QQ Qfx Qab QN Qkh Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcI QXZ QbcY QWa Qkq QJ.
Lemma Ygaf(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->Yuw ev rec s t \/YgYm s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(YgYn _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s), (f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
pose proof(YHl ev rec s u Eq St)as A.
assert(Check:Yeo(effect_function YcN 1)YfYc=true)by(vm_compute;reflexivity).
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
pose proof(YgXn ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A))Rej Fl)as B.
exact(YvR ev rec s u t A(YvR ev rec u last t B(YHl ev rec last t Exit(proj1(proj1 B))))).
Qed.
Lemma Ygag(u en mid t post last:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaX r ->Y47 u en mid t r ->Yj mid=Yj last ->Yuw ev rec post last ->Yuw ev rec post t.
Proof.
intros M Fr Gap Flow[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)]E A.
- exact(YvR ev rec post last t A(YHl ev rec last t(eq_trans Exit E)(proj1(proj1 A)))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
pose proof(YHl ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(YI _ _ _ _ Run M).
pose proof(YgXn ev rec Fr Gap _ v w 1 _ started_tail_checked Mv(proj1(proj1 B))Tail Flow)as C.
exact(YvR ev rec post last t A(YvR ev rec last v t B(YvR ev rec v w t C(YHl ev rec w t Exit(proj1(proj1 C)))))).
Qed.
End QbdH.
Module QbdI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYy QEF QbcH QL7 QbYx QT Qap Qfp Qbo QQ Qf2 Qac QJ QN QSr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QBv.
Import QbdD QbdE Qad Qae QU.
Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).
Definition Ygah:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached root h(panLang.Call(Some(None,None))f args)en ->R x ->Yn x hp ->w2n(Yac hp size)<=w2n Yy -> (w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yac hp size)) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yac hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.
Lemma output_quiet k size f args:fills_output k size f args=true ->YeU f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.
Lemma Ygai:mapped h ->Ygah ->Y3T root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call x(strlit "alloc")[panLang.Const size]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
2:{ injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjH(b,set_locals ls(dec_clock x))(proj1 Mx) (YsZ x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(Sh&Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in*.
set(call:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as<- <-.
match goal with|-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _)end.
injection A as<-.
assert(Fd:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u size v(proj1 Mx)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Byte&_).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None/\R mid).
{ assert(Good:YaX out)by(destruct out;[injection Run as<- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as<- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as<- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as<- <-;contradiction].
- destruct(negb _)in Write;[injection Write as<- <-;contradiction|].
injection Write as<- <-;split;[reflexivity|].
match goal with|-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _)end.
refine(Step k size f args x hp en p l sh val z Fill AtC Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjH(p,set_locals l(dec_clock en))(proj1 Men) (YsZ en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> &I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End QbdI.
Module QbdJ.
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
Import Qwr QN Qat QO0 QEF QbZ2 Qas Qap Qan Qae QwK Qfp Qkh QaT Qad.
Import alist.
Import extra.
Import QTg QbdD QT QD2 Qse Qqf Qbe QJ QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition writer_cells {F}(en z:state 64 F)(hp:word 64):Prop:=globals z=globals en/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory en a) /\ (forall a,scratchStart<=w2n a ->memory z a=memory en a).
Lemma Ygaj {F}(x en z:state 64 F)hp size body ret:Yn x hp ->w2n(Yac hp size)<=w2n Yy ->w2n hp+w2n size<=w2n(Yac hp size) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yac hp size)) ->memaddrs en=memaddrs x ->be en=be x ->evaluate(body,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp ->fresh_output x z hp(Yac hp size).
Proof.
intros P Max Room Mem Gl D B Run(G&Low&High).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
constructor.
- exact P.
- unfold Yn;rewrite G,Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros k Ne;rewrite G,Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(eq_trans Dz D).
- exact(eq_trans Bz B).
- intros a A End;rewrite(Low a A End),Mem;reflexivity.
- intros a A;rewrite(High a A),Mem;reflexivity.
Qed.
Lemma Ygak {F}(en z:state 64 F)hp ret:code en=Yi ->Ya en(strlit "out")hp ->w2n hp+32<=scratchStart ->evaluate(Yh guestFn_u256_to_be32,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp.
Proof.
intros C Key Room Run.
destruct(YdNy en z hp ret C Key ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia)Run)as(G&W).
split;[exact G|split;intros;apply W;lia].
Qed.
Definition output_callee(f:mlstring) (size:word 64)(b:prog 64):Prop:= (size=n2w 32/\f=strlit "u256_to_be32" /\b=Yh guestFn_u256_to_be32) \/ (size=n2w 24/\ ((f=strlit "compute_contract_address" /\b=Yh guestFn_compute_contract_address) \/ (f=strlit "compute_create2_contract_address" /\b=Yh guestFn_compute_create2_contract_address))).
Lemma Ygal {F}(en:state 64 F)k size f args hp b ls rt:code en=Yi ->fills_output k size f args=true ->Ya en k hp ->QJ.entry_call en f args b ls rt ->output_callee f size b/\Ya(set_locals ls(dec_clock en))(strlit "out")hp.
Proof.
intros C A Key(vs&Eval&Look&_).
assert(F1:FLOOKUP Yi(strlit "compute_contract_address")=Some( [(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP Yi(strlit "compute_create2_contract_address")=Some( [(strlit "addr",One);(strlit "salt",One);(strlit "code",One);(strlit "n",One);(strlit "out",One)], (Yh guestFn_compute_create2_contract_address,One)))by(vm_compute;reflexivity).
unfold fills_output in A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end.
all:apply andb_true_iff in A as[A Name];apply andb_true_iff in A as[Dst Size];apply bool_decide_spec in Dst,Size,Name;subst f size;rewrite<-Dst in Eval;cbn[extra.OPT_MMAP]in Eval;unfold Ya in Key;change(eval en(Var Local k))with(FLOOKUP(locals en)k)in Eval;rewrite Key in Eval;repeat match type of Eval with context[eval ?st ?q]=>destruct(eval st q);try discriminate Eval end;cbn in Eval;try discriminate Eval;injection Eval as<-;unfold lookup_code in Look;rewrite C in Look;first[rewrite YeW6 in Look|rewrite F1 in Look|rewrite F2 in Look];destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split; [unfold output_callee;auto 8|unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
End QbdJ.
Module QVs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV QT Qqq Qav Qap QQ Q1c QbSU Qac ReachKey Qaq QJ QN QCO QbST.
Import Qcf QU QuM.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Definition alive_call(q:prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "is_account_alive") |_=>false end.
Definition Ygam:=Eval vm_compute in grow_bad alive_call[]20.
Definition YYm f:=negb(Ydz Ygam f).
Definition Ygan op q:=alive_call q&&match q with|panLang.DecCall _ _ _[Var Local name]_=>negb(bool_decide(name=YhS op)) |_=>true end.
Example alive_closed:forallb(YaD alive_call YYm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example funds_alive_scan op:(op=241 \/op=242) ->donly alive_call YYm 8(YeM op)=true/\ rrk_check alive_call YYm(fun _=>true)(fun _=>true)(YhS op)(YNS op)=true/\ forallb(YaD(Ygan op)YYm)(functions guestAst)=true/\ excludes_site(Ygan op)YYm(YeM op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma YYU {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->Ygs e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(YgS9 op Op)as(Cut&_&Scan&_).
destruct(funds_alive_scan op Op)as(Only&Check&Closed&No).
assert(Mk:alive_call site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(YgAP alive_call YYm(YhS op)alive_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(YgAG alive_call YYm(fun _=>true)(fun _=>true)(YhS op)(YNS op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdFD;intros;exact I)alive_closed(YNS op)Check z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)No At)as E.
unfold Ygan in E;rewrite Mk in E.
assert(Args:args=[Var Local(YhS op)]).
{ destruct site;try discriminate E;destruct Here as(_& <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QVs.
Module QbdK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbf Qlu QCm Q9A Qbca QEF QE5 Qas QZ QT QU Qan Qaa Qap QbFZ Qah QaE Qf8 QQ Qba Qac Qai QJ QaU Qaj QY QN Qkc QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Ygao input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->Yet en bs tx target ->C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yl z ev 32=Yl en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygo en bs tx target Read Mode)as(Kp&Kb).
destruct(YgMW input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
split.
2:{ unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yl;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygap input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->Yet en bs tx target ->C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yl z ev 32=Yl en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygo en bs tx target Read Mode)as(Kp&Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfYo input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
split.
2:{ unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yl;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygaq input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yl z ev 32=Yl en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
pose proof(Ygap input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as(Mid&Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ transitivity(Yl y ev 32);[exact(f_equal(fun m=>m(ev+n2w 32)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold Yl.
transitivity(memory y(rec+n2w i)%w);[exact(f_equal(fun m=>m(rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
End QbdK.
Module QbdL.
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
Import QbYv Qas Qab QT QU Qan Qah QS3 QQ QbF QtJ Qnz Qac Qai QJ QY QaJ QQ6 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbYw.
Theorem Ygar input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YgR7 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YgRC bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgR8 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbdL.
Module QbdM.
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
Import QbNb Qhr Qml QcD Qju QbUo Qc7 QT Qag QU Qan Qah QnM QQ QbF QtJ Qnz Q2b Qac Qai Qp9 Qaf QJ QbR QY QSv QaJ QaR QQ6 QN QG Qae QzD QS3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygas input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(YjX input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QS3.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(YyS input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf4c en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfvi ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(Yfvh ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgIQ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
End QbdM.
Module QbdN.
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
Import QaD QbZ QT QU Qan Qah QS3 QQ QbF QtJ Qnz Q2b Qac Qai QJ QkM QY QSv QaJ QaR QQ6 QN QG QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygat input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ycb s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
apply(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
exact Own.
Qed.
End QbdN.
Module QbdO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbFs Qlu QCm Qe5 QbYw QbX9 Q9A QbZE QE5 Qas QZ QT QU Qan Qaa Qap Qah QaE Qf8 QQ Qba Qac Qai QJ QaU QY QN Qkc QG QdU Qae Qat QaT QbdL QbdM Qbcc QbdN QbUp QbFZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem Ygau input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->Yet en bs tx target ->C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygo en bs tx target Read Mode)as(Kp&Kb).
destruct(YfZe input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia)Run)as(Iz&Lz).
assert(R:Yfz en z bs tx msg fence first).
{ intros owns Own;exists owns;split;[|auto].
exact(Ygat input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run T Sponge target Kp Kb Addr RM owns Own). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfYo input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
destruct(proj2(Ygar input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W&Rest).
pose proof(YgZ5 en z _(proj1 M)Run)as Keys.
pose proof(YgZ4 en z sp ret M Sp Run)as Sz.
split.
- split.
+split;[exact(Yrd o en z _ _ _ _ _ Reg R)|].
refine(YgRv en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(YrG o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
*intros L I;exact(YgIV input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
*intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(Ygas input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+refine(YjP en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yl;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold Yn8 in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YgZ6 en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yn in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End QbdO.
Module QbdP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbYw Q9A QbZE QE5 Qas QT QU Qan Qap Qah QaE QQ Qba Qac Qai QJ QY QN QG Qat QaT Qad QbdO Qbf Qaj Qbca.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem paid_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
pose proof(Ygau input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Move y);assumption.
Qed.
End QbdP.
Module QbdQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QCm QbdK QbdP QEb QbX9 Q9A Qbca QO0 QEF QbcS QKv QSf QE5 Qas QzG QT QU Qli Qan Qaa Qap Qbl QaG Qft Qah QmG QaE Qf8 Qfp QmL QQ Qba Qac Qai Qaq QJ Qab QY QN QG Qak Qar Qad QZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygav input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->Yz8 s ev msg bs ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->reached(before_mark Yb8(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs addr).
{ refine(YgYR op h x ev bs site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter _).
exact(YgMf s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:Yet en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgSS input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygao input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYU op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygaq input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QbdQ.
Module QbdR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIP QT Qav Qcf Qbs QbN Q8t QbG1 QJ QlI QY QN QCO QAu QbST.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Section Route.
Variables(target leaf:prog 64->bool) (allow:funname->bool).
Fixpoint route_to(p:prog 64):option(prog 64):=if target p then Some p else if leaf p then None else match p with|Seq a b=>if excludes_site leaf allow a then route_to b else None|Dec _ _ _ b=>route_to b|DecCall _ _ f _ b=>if allow f then route_to b else None|_=>None end.
Hypothesis closed:forallb(YaD leaf allow)(functions guestAst)=true.
Lemma Ygaw {F} p node:route_to p=Some node ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->leaf goal=true ->exists x,reached p s node x/\reached node x goal t.
Proof.
induction p;intros Scan st last goal C Reach Mark;cbn[route_to]in Scan;destruct(target _)eqn:Test in Scan;try solve[injection Scan as<-;exists st;split;[constructor|exact Reach]].
all:repeat match type of Scan with context[if ?b then _ else _]=>destruct b eqn:? in Scan end;try discriminate Scan.
all:destruct(Ya3 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try congruence;pose proof(YfE _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Here.
- inversion Edge;subst.
destruct(IHp Scan _ _ _ Cu Tail Mark)as(x&A&B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+match goal with H:excludes_site leaf allow _=true|-_=>pose proof(YaR leaf allow closed _ _ _ _ Cu H Tail);congruence end.
+destruct(IHp2 Scan _ _ _ Cu Tail Mark)as(x&A&B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _,H:allow _=true|-_=>pose proof(YeI leaf allow closed _ _ _ _ _ _ C E H)as No end.
pose proof(YaR leaf allow closed _ _ _ _ Cu No Tail);congruence.
+destruct(IHp Scan _ _ _ Cu Tail Mark)as(x&A&B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
Qed.
End Route.
Definition price_leaf(q:prog 64):bool:=wmark(strlit "code_address")q||match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of") |_=>false end.
Definition Ygax:=Eval vm_compute in grow_bad price_leaf[]20.
Definition Y6a f:=negb(Ydz Ygax f).
Example price_leaf_closed:forallb(YaD price_leaf Y6a)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ygay op:=price_and_warm(YhS op)(YdFf op).
Example price_route op:(op=244 \/op=250) ->route_to price_site price_leaf Y6a(Ydu(Yh(Ygd op)))=Some(Ygay op).
Proof. intros[->| ->];reflexivity. Qed.
End QbdR.
Module QbdS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV QT QU Qav Qap Qcf QzY Qbs QQ QjM QQR QeU Q1c QbSU QbG1 Qon ReachKey QbG3 QJ QlI QY QN QCO QAu QbST.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaD m ax)(functions guestAst)=true.
  Lemma Ygaz {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:state 64 F)q bound,nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->Ylj s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Ylj z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(Ytk _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaR m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:Yzo s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(YgAO s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;pose proof(Y3L s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;pose proof(proj1 Ps)as(_&_&Stack&_);pose proof(YdEU key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdET key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];cbn[scanned_to];rewrite Price;exact Kz end end.
Qed.
End PriceReach.
Import ListNotations.
Definition Ygb0:=Eval vm_compute in grow_bad price_site[]20.
Definition outside_price f:=negb(Ydz Ygb0 f).
Example closed_price:forallb(YaD price_site outside_price)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example price_scan op:(op=244 \/op=250) ->donly price_site outside_price 7(Ydu(Yh(Ygd op)))=true/\ rrk_check price_site Yfa5(wlf op)wal(YhS op)(Yo5 op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem Ygb1 {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped e ->YH ev ->let J:=fun u=>Ylj u ev rec ev bs pl rows n bo arr tx log builder msg fence first in J e ->reached(Ydu(Yh(Ygd op)))e goal x ->price_site goal=true ->J x/\Ya x(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(price_scan op Op)as(Scan&Check).
destruct(Ygaz price_site outside_price(YhS op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)_ _ e x goal false(cut_setup op Op)Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
split.
- exact(Yfa9 op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz Kz Rs Mk).
- exact(proj2(YgAG price_site Yfa5(wlf op)wal(YhS op)(Yo5 op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdFD;intros;exact I)price_spine_checked(Yo5 op)Check z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End QbdS.
Module QbdT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf QIP Qas QT QU Q0X Q6n QDc Qbg Qav Qap QzY Qf8 Q8J Qbs QbN QDV QQ QeU QGG Q34 Q8t QbHW Q8Y Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygb2(q:prog 64):bool:=match q with|DecCall _ _ f _ b=>Y6a f&&excludes_site price_leaf Y6a b|panLang.Call(Some(_,None))f _=>Y6a f|_=>false end.
Lemma Ygb3 q(s x:S)site:Ygb2 q=true ->mapped s ->reached q s site x ->price_leaf site=true ->site=q/\x=s.
Proof.
intros Scan M At Mark.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&Tail)];[auto|].
pose proof(proj1 M)as C;pose proof(YfE _ _ _ _ C Edge)as Cu.
assert(No:excludes_site price_leaf Y6a a=true).
{ destruct Edge;try discriminate Scan.
- destruct kind as[[d[hand|]]|];try discriminate Scan.
exact(YeI _ _ price_leaf_closed _ _ _ _ _ _ C H Scan).
- apply andb_true_iff in Scan as[A B].
exact(YeI _ _ price_leaf_closed _ _ _ _ _ _ C H A).
- apply andb_true_iff in Scan;exact(proj2 Scan). }
pose proof(YaR _ _ price_leaf_closed _ _ _ _ Cu No Tail);congruence.
Qed.
Lemma Ygb4 op:(op=244 \/op=250) ->Ygb2 YjG=true/\Ygb2(YdFf op)=true/\ Ygb2 delegated_warm=true/\excludes_site price_leaf Y6a delegation_charge=true.
Proof. intros[->| ->];vm_compute;auto. Qed.
Lemma charge_site(s x:S)site:mapped s ->reached(Seq delegation_charge delegated_warm)s site x ->price_leaf site=true ->site=delegated_warm/\evaluate(delegation_charge,s)=(None,x).
Proof.
intros M At Mark.
destruct(Ygb4 244(or_introl eq_refl))as(_&_&Check&No).
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(a&u&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ price_leaf_closed _ _ _ _(proj1 M)No Tail);congruence.
- assert(Mu:mapped u)by(eapply YI;[eassumption|exact M]);destruct(Ygb3 _ _ _ _ Check Mu Tail Mark)as(-> & ->);auto.
Qed.
Section Exclusion.
Context(ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation J:=(fun x:S=>Ylj x ev rec ev bs pl rows n bo arr tx log builder msg fence first).
Definition Ygb5 site(x:S):Prop:=exists f args p ls rt,YJ site f args/\QJ.entry_call x f args p ls rt/\ (f=strlit "warm_address" ->~YGQ(set_locals ls(dec_clock x))ev) /\ (f=strlit "ext_code_of" ->let en:=set_locals ls(dec_clock x)in Yff en bs pl rows n bo arr tx log builder msg fence first -> ~exists target,Ya en(strlit "addr")target/\Yet en bs tx target).
Lemma Ygb6(x:S)k sh name tail key:mapped x ->Yff x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yet x bs tx key -> ~Ygb5(DecCall k sh(strlit "ext_code_of")[Var Local name]tail)x.
Proof.
intros M Handles Word Key(f&args&p&ls&rt& (<- & <-) & (vs&Args&Look&_) &_&Bad).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
apply(Bad eq_refl).
- match goal with|-Yff ?st _ _ _ _ _ _ _ _ _ _ _ _=>exact(conj(YiX x st _ _ _ _ _ _ _ _ _ _ _ _(proj1 Handles)eq_refl eq_refl eq_refl)(proj2 Handles))end.
- exists key;split;[reflexivity|eapply YC6;[exact Key|reflexivity|reflexivity|reflexivity]].
Qed.
Lemma Ygb7(g x:S)val site:mapped g ->YH ev ->J g ->YdFX g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val -> (forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YW0 g site x ->price_leaf site=true ->~Ygb5 site x.
Proof.
intros M Fr(Live&_)Priced Dl Project At Mark.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold YW0 in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)]; [injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g site x)in Tail.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(? & ? &Impossible&_)];[discriminate Mark|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g site x)in Tail.
destruct(charge_site g x site M Tail Mark)as(-> &Run).
destruct(YdFZ g x ev rec ev bs pl rows n bo arr tx log builder msg fence first key M Fr Fr(or_introl eq_refl)Live Rel Run)as(_&K&Loc).
intros(f&args&p&ls&rt& (<- & <-) &Enter&Bad&_).
apply(Bad eq_refl);exists key;split;[|exact K].
exact(YdFF x(strlit "code_address")key p ls rt(YI _ _ _ _ Run M)ltac:(unfold Ya;rewrite Loc;exact Word)Enter).
Qed.
Lemma Ygb8 tail(g x:S)val site: (Ygb2 tail=true/\exists rest,tail=YddN rest) ->mapped g ->YH ev ->J g ->YdFX g ev val ->YddA g bs tx val ->FLOOKUP(locals g)(strlit "dl")=Some val -> (forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached(Seq YW0 tail)g site x ->price_leaf site=true ->~Ygb5 site x.
Proof.
intros Op M Fr Entry Placed Pr Dl Project At Mark.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- exact(Ygb7 u x val site M Fr Entry Placed Dl(Project 1)Tail Mark).
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate M)as Mu.
destruct(Ygb3 _ _ _ _(proj1 Op)Mu Tail Mark)as(-> & ->).
destruct Entry as(Live&Ix&Handles).
destruct(YddM g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)Live Ix Pr Placed Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
pose proof(Yfdc g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)Live Handles Placed Dl(Project 1)Gate)as Hu.
destruct(proj2 Op)as(rest& ->);unfold YddN.
refine(Ygb6 u _ _ _ _ key Mu(conj Iu Hu)_ Ku).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Ygb9 tail(mid x:S)val site: (Ygb2 tail=true/\exists rest,tail=YddN rest) ->mapped mid ->YH ev ->J mid ->YdFX mid ev val ->YddA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price tail)mid site x ->price_leaf site=true ->~Ygb5 site x.
Proof.
intros Op M Fr Entry Placed Pr Dl At Mark.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
refine(Ygb8 tail g x val site Op M Fr(YnQ mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Entry) (YZb mid g ev val eq_refl Placed)(YddB mid g _ _ _ Pr eq_refl eq_refl eq_refl)_ _ Tail Mark).
- exact Dl.
- intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS.
Qed.
End Exclusion.
End QbdT.
Module QbdU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIP QT Q8t QbG1 QJ QN QCO QuM QbdR QbdS QbdT QKr Q1c QWA Qbl Q8J.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Definition paid_tail op:=after_warm_tail(YNS op).
Definition YgbA op:=price_and_warm(YhS op)(paid_tail op).
Lemma YgbB op:(op=241 \/op=242) ->route_to price_site price_leaf Y6a(YeM op)=Some(YgbA op) /\ Ygb2(paid_tail op)=true/\ (exists rest,paid_tail op=YddN rest).
Proof. intros[->| ->];split;[reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]|reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]]. Qed.
Definition YgbC op:=before_mark price_site(YNS op).
Lemma YgbD op:(op=241 \/op=242) ->checked_binding_spine price_site outside_price(YNS op)=true/\ fallthrough_check(Yfa6 op)Yfa7(YgbC op)=true/\ keeps_operand_on_descent(YhS op)(Yfa6 op)(YgbC op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End QbdU.
Module QbdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV QT QU Qap QzY QQ Q1c QbSU QbG1 ReachKey QJ QN QCO.
Import QbdU QuM QbdS QcA QWA QbG0 Qbf QIP QKr Qab Qaj QUd Qaf Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgbE {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Ylj x ev rec root bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s(YhS op)(ev+n2w 240)%w ->evaluate(YgbC op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->J x ->J y).
{ intros x y E;apply(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(YgbD op Op)as(_&Checked&Keeps).
refine(YdFE(YgbC op)s J(YhS op)(ev+n2w 240)%w Same(Yfa6 op)Yfa7 _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(YdJ _(Yb3 5)q Read x y None(YN _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+assert(Orig:q=YdFd(YhS op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(Yfa4 x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold Yfa7 in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+apply bool_decide_spec in Charge;eapply Yddn;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;eapply Yddn;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem YgbF {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ylj s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->reached(YNS op)s goal x ->price_site goal=true ->Ylj x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YgbD op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfS _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(YgbE op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YnQ t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QUd.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
Lemma YgbG op:(op=241 \/op=242) ->donly price_site outside_price 8(YeM op)=true/\ rrk_check price_site outside_price(fun _=>true)(fun _=>true)(YhS op)(YNS op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem YgbH {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->let J:=fun u=>Ylj u ev rec ev bs pl rows n bo arr tx log builder msg fence first in J e ->reached(YeM op)e goal x ->price_site goal=true ->J x/\Ya x(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgS9 op Op)as(Cut&_&Sc&_).
destruct(YgbG op Op)as(Scan&Check).
destruct(Ygaz price_site outside_price(YhS op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Sc).
split.
- exact(YgbF op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz Kz Rs Mk).
- exact(proj2(YgAG price_site outside_price(fun _=>true)(fun _=>true) (YhS op)(YNS op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdFD;intros;exact I)closed_price(YNS op)Check z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End QbdV.
Module QbdW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbZI QbZJ QSf QE5 Qas QT QU Qli Q0X QdX Qan QaF Qap QaG Qft Qah QaE Qf8 Qfp QQ Qba QeU Qac Qai Qaq QJ Qab QlI QY QN QG Qaz Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation C:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgbI(start d:S)op:Prop:=exists f0 h ev rec a site f args x p ls rt val z, (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\ Yh(Yax op)=Yh f0/\ reached QG.entry_call start(Yh f0)h/\reached Yz d(Yh f0)h/\ Yj h=Yj s/\ YF s ev/\YH ev/\w2n rec+104<=w2n ev/\ Ye0 ev rec a/\Yfq ev rec a/\cellP s ev rec a(memory s a) /\ (f=strlit "warm_address" \/f=strlit "ext_code_of") /\YJ site f args/\ reached(Ydu(Yh f0))h site x/\C ev rec a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "warm_address" ->~YGQ(set_locals ls(dec_clock x))ev) /\ (f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\ (f=strlit "ext_code_of" ->let en:=set_locals ls(dec_clock x)in Yff en bs pl rows n bo arr tx log builder msg fence first -> ~exists target,Ya en(strlit "addr")target/\Yet en bs tx target) /\~C ev rec a z.
Lemma YgbJ input ctxt s0 k sys d op lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yaj bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgSI s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->YgbI start d op.
Proof.
intros D start main Sys Dispatch U P Time Sponge KeyGap After Order Layout(f0&h&ev&rec&a&site&f&args&x&p&ls&rt&val&z&Kind&Fn&Hit&LocalHit&E&Ev&Fr&Gap&Clear&Hand&Cell&Names&Here&At&Live&Enter&Run&Cold&Site&Lost).
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
intros ->en Idx(target&Addr&Mode);apply Lost.
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Handler.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
exact(proj1(YgSD input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode(YgSG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live)Idx Run)).
Qed.
End Loss.
End QbdW.
Module QbdX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qqq QU QDc QbHU Qan Qap QzY Qah Qf8 Qak6 QDV QQ Qba Qac Qai Q34 QJ QaS QY QN QbHT QG Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YgbK input ctxt s0 k sys en z lower orig val ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YjG en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->let J:=fun u=>Ylj u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YH ev ->J en ->Ya en(strlit "addr")orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(YjG,en)=(Some(panSem.Return val),z) ->J z/\YdFX z ev val/\YddA z bs tx val.
Proof.
intros D start main Sys RealPrice U Saved Time Floor Order J Fr(Live&Ix&Handles)Aen High Fit Call.
pose proof(reached_root main sys)as Active.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys RealPrice))as Ms.
set(P:=fun u:state 64 HostMemory.HostMemory=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first).
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(YfdY input ctxt s0 k sys sys(set_locals l(dec_clock en))y orig v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(YiX en(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Fr(N.le_refl _) (Ype en(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact Hy|]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(YfdZ en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(PriceEntry pc l sh v y Entry E))).
pose proof(YdFR en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Pz.
pose proof(YdFY en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Placed.
destruct(YddG input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(YiX en en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
exact(conj(conj Pz(conj Iz Hz))(conj Placed Pr)).
Qed.
End QbdX.
Module QbdY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdW QbdS QbdR QbdT QbdX QSf Qas QT QU Qli QDc Qan QaF Qaa Qap QzY QaG Qah Qbs QoL QDV QQ Qba Qac Qai Q34 Q8t QbG1 Qaq QJ Qaj QlI QY QN QG QCO Qak QAu Qar Qad QIP Qbl Q8J.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YgbL input ctxt s0 k sys h s x f0 mark name tail site lower ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (Ygb2 tail=true/\exists rest,tail=YddN rest) ->mapped h ->YH ev ->let J:=fun u:state 64 HostMemory.HostMemory=>Ylj u ev rec ev bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s name(ev+n2w 240)%w ->reached(before_mark mark(Yh f0))h(price_and_warm name tail)s ->reached(price_and_warm name tail)s site x ->price_leaf site=true -> ~Ygb5 ev bs pl rows n bo arr tx log builder msg fence first site x.
Proof.
intros D start main Sys Handler U P Time Floor Order Op Mh Fr J Js Orig Price At Mark.
pose proof(path_mapped _ _ _ _ Mh Price)as M.
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Look)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look];reflexivity);assert(Je:J en)by exact(YnQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Js).
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (M:mapped en)Tail Mark)as(-> & ->).
exact(Ygb6 ev bs pl rows n bo arr tx log builder msg fence first en(strlit "code")(Comb[One;One])(strlit "addr")YdFM orig M(proj2 Je)Aen(or_introl Range)).
- assert(Real:reached main sys YjG en).
{ destruct(Yg4 mark _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local name]Handler Price(conj eq_refl eq_refl))as(a&R&Here).
eapply reached_child;[exact R|];destruct a;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Run end.
destruct(YgbK input ctxt s0 k sys en _ lower orig _ ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Real U P Time Floor Order Fr Je Aen(proj1 Range)(proj2 Range)Run)as(Jz&Placed&Pr).
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end.
match type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>refine(Ygb9 ev rec bs pl rows n bo arr tx log builder msg fence first tail mid x rv site Op(YI _ _ _ _ Run M)Fr(YnQ z mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Jz) (YZb z mid ev rv eq_refl Placed)(YddB z mid _ _ _ Pr eq_refl eq_refl eq_refl)_ Tail Mark)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YgbM input ctxt s0 k sys s d op lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ s ->YfD bs pl rows n bo arr tx log builder msg fence first s -> ~YgbI s bs pl rows n bo arr tx log buf address msg fence first lo start d op.
Proof.
intros D start main builder Sys Dispatch U P Time Floor Order Arena(Ix& (child&r&aa&ak&_&_&_& (E' &_) &Linked) &_) (f0&h&ev&rec&a&site&f&args&x&p&ls&rt&val&z&Kind&Fn&Hit&LocalHit&E&Ev&Fr&Gap&Clear&Hand&Cell&Names&Here&At&Live&Enter&Run&Cold&Site&Bad&Lost).
unfold YF in E',Ev;rewrite Ev in E';injection E' as<-.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op& <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Mark:price_leaf site=true).
{ destruct Names as[W| ->].
- rewrite(proj1(Site W));reflexivity.
- unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(price_route opcode Op)h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E) (conj(YMB bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena(proj1 Cell)(ex_intro _ aa(ex_intro _ ak Linked)))Ix)). }
destruct(Ygb1 opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgbL input ctxt s0 k sys h mid x(Ygd opcode)YgI(YhS opcode) (YdFf opcode)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Dispatch LocalHit)U P Time Floor Order(conj(proj1(proj2(Ygb4 opcode Op)))(ex_intro _ _(YddP opcode Op)))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold Bad))).
Qed.
End QbdY.
Module QbdZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdV QbdU Q9A QbdR QbdY QbdT QEF QSf Qas QzG QZ QT Qli QeY Qb1 Qan Qaa Qap QzY Qbl Qft Qah QmL QyM QQ Qba QeU Qac Qai QbG1 Qaq QJ Qab Qaj QY QN QbHO QG QCO Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgbN(h:S)f0 ev:Prop:=forall site x,reached(before_mark Yb8(Yh f0))h site x ->price_leaf site=true -> ~Ygb5 ev bs pl rows n bo arr tx log builder msg fence first site x.
Theorem YgbO input ctxt s0 k sys h op ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=241 \/op=242) ->mapped h ->Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Yff s bs pl rows n bo arr tx log builder msg fence first ->YH ev ->YaE s ev rec ->YgbN h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix Fr Live0 site x At Mark.
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E) (conj(YMB bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena Live0 Root)Ix)). }
destruct(YgbH op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgbL input ctxt s0 k sys h mid x f0 Yb8(YhS op) (paid_tail op)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order(proj2(YgbB op Op))Mh Fr Js Orig Price Tail Mark).
Qed.
End Loss.
Lemma YgbP input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(before_mark Yb8(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\Yl z ev 32=Yl x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
split.
2:{ unfold Yl.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfdT input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run). }
intros i I;unfold Yl.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(YfdT input ctxt s0 k sys sys en z target v(rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End QbdZ.
Module Qbda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcG QbdQ QbX9 Q9A Qbca QSr QbdZ QO0 QbdR QEF QWb QHf QbZ2 QbZ3 QSf QL7 Qas QZ QT Qli Qb1 Qap QbD QaE Qbo Qql QdJ QmL QQ Qac Qaq QJ Qab Qaj QN QG QCO Qar Qa7 QaV QBv Q6b QbdE Qfp QdX QCm.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgbQ(h:S)early second ev rec watch:Prop:=Y3T(creation_cut early second)h(fun x=>Live ev rec watch x/\record_words s x rec).
Definition YgbR(h:S)second ev rec watch:Prop:=forall site f args,(second=false/\f=strlit "get_account") ->YJ site f args ->forall x p ls rt v z,reached(creation_prefix second)h site x ->Live ev rec watch x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->Live ev rec watch z/\record_words x z rec.
Lemma YgbS(start h pre:S)early second r ev rec watch:code start=Yi ->reached QG.entry_call start(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->mapped h ->Yj h=Yj s ->evaluate(creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ye0 ev rec watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YgbQ h early second ev rec watch ->YgbR h second ev rec watch ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Pair Extra.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgaY s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h early second Mh _ Pair h r pre(reached_root _ _)InitH Run Flow).
intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
assert(Lift:exists q,reached(creation_prefix second)h q x/\YJ q f args).
{ destruct early;[exact(Yg4 YOB _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|Other].
2:{ destruct(Extra site f args Other Here x p ls rt v z Visit I0 Enter Body Good)as(Lz&W).
exact(conj Lz(YrM s x z rec Rx W)). }
subst f.
{ destruct(Yg4 YjM _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(YrM s x z rec Rx);exact(Y8z start x z site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End Qbda.
Module Qbdb.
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
Import Qwr QaE QN Qat QO0 QbX9 Qlu QEF QbZ2 Qas Qap Qan Qae QwK Qfp Qkh QaT QbcG Qad Qct QTg Qbcr Qbct Qbcs QE5 Q9A QWb Qbda QBv QbdD QbdI QQ QJ QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YgbT x z hp stop:fresh_output x z hp stop ->Live x ->Live z.
Proof.
intros Out((((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga) &W).
destruct(YgZh x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ&Bz&Az&Wz).
assert(St:Ya9 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(YgZn x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)as(Tz&Lz&Res&Fields).
split;[|exact(YrM s x z rec W Wz)].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(Yrd s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(YrG s x z ev msg Target Fields))).
split.
+intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor address lo L Before After(Rows L Seed)).
+destruct Layout as(ws&item&L&Work&_&_&_&C&_).
intros w q key K.
exact(YgZm x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb Work C w q key K(Cache w q key K)).
Qed.
Definition YgbU(h:S)second:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Live x ->Yn x hp ->w2n(Yac hp size)<=w2n Yy ->w2n hp+w2n size<=w2n(Yac hp size) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yac hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->fresh_output x z hp(Yac hp size).
Theorem YgbV h early second:mapped h ->YgbU h second ->YgbQ s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch.
Proof.
intros M Steps;apply(Ygai _ h Live M).
intros k size f args x hp en b ls rt val z Fill Visit I H Max Room Mem Gl D B Key Enter Run.
refine(YgbT x z hp(Yac hp size)_ I).
refine(Steps k size f args x hp en b ls rt val z Fill(QbdE.YgaX early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydo x hp q H Q)as ->;exact Bound.
Qed.
End Prefix.
End Qbdb.
Module Qbdc.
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
Import Qwr QN Qat QO0 QbX9 QEF QbZ2 Qas Qap Qan Qae QwK Qfp Qkh QUO QaT QbcG Qad.
Import alist.
Import extra.
Import QTg QD2 Qqf Qbe QJ QU QQ QbdJ Qbdb QBv QbdE Qbda QT QmQ QcB Qag Qac Q9A.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Lemma YgbW(h en:S)second site:mapped h ->Scratch h ->reached(creation_prefix second)h site en ->Scratch en.
Proof.
intros M(St&Pad&Bounds)R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YWF(creation_prefix second)=true/\ keeps_key(strlit "keccak_pad")YWF(creation_prefix second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yaf _ _ Cs _ h site en(proj1 M)(proj1 Q)R))as A.
pose proof(proj2(Yaf _ _ Cp _ h site en(proj1 M)(proj2 Q)R))as B.
unfold Yb5;rewrite A,B;auto.
Qed.
Definition YgbX(fn:decl 64):Prop:=forall(e z:S)hp stop ret,mapped e ->Scratch e ->Yn e stop ->aligned 3 stop ->w2n YG<=w2n hp ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yy ->Ya e(strlit "out")hp ->evaluate(Yh fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.
Theorem YgbY(s h:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second:mapped h ->Scratch h ->w2n YG<=w2n bs ->YgbX guestFn_compute_contract_address ->YgbX guestFn_compute_create2_contract_address ->YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second.
Proof.
intros M Layout Floor OneAddr TwoAddr k size f args x hp en b ls rt val z Fill Visit I P Cap Room Mem Gl D B Key Enter Run.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW h en second _ M Layout Visit)as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygaj x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Low:w2n YG<=w2n hp).
{ destruct I as(((_&_& (Ix&_) &_) &_) &_).
destruct(YCH x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q&old&fresh&warm& (H&_&_&T&F&A&Top&FH&_) &_).
pose proof(Ydo x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(OneAddr e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Low Room Cap Dest Run).
- exact(TwoAddr e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Low Room Cap Dest Run).
Qed.
End Qbdc.
Module Qbdd.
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
Import QT Qag ProtectedGlobal QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition helpers:=List.map strlit["trap_with";"heap_mark";"heap_release";"alloc";"memcpy";"memzero";
"keccak256";"keccak_absorb_block";"keccak_f1600";"rlp_be_len";"rlp_put_be";
"rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";
"rlp_encode_word";"rlp_encode_list_header"].
Definition allow f:=existsb(fun k=>bool_decide(k=f))helpers.
Fixpoint heap_only(q:prog 64):bool:=match q with|Seq a b|If _ a b=>heap_only a&&heap_only b|While _ b|Dec _ _ _ b=>heap_only b|DecCall _ _ f _ b=>allow f&&heap_only b|panLang.Call None f _|panLang.Call(Some(None,None))f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f|panLang.Call _ _ _=>false|Assign Global dst _=>bool_decide(dst=strlit "heap_ptr") |Assign Local _ _=>true|_=>elementary_global_frame(strlit "heap_ptr")q end.
Lemma YgbZ k:k<>strlit "heap_ptr" ->forall q,heap_only q=true ->keeps_key k allow q=true.
Proof.
intros Ne q;induction q;cbn[heap_only keeps_key elementary_global_frame];intro A;try discriminate A;try reflexivity;try solve[auto|apply andb_true_iff in A;apply andb_true_iff;intuition].
- destruct v;[reflexivity|];apply bool_decide_spec in A;subst;apply bool_decide_spec;congruence.
- destruct o as[[[[[|]key]|][b|]]|];try discriminate A;now rewrite A.
Qed.
Definition Ygba(item:funname*(list(varname*shape)*(prog 64*shape))):=negb(allow(fst item)) ||heap_only(fst(snd(snd item))).
Lemma Ygbb:forallb Ygba(functions guestAst)=true/\ heap_only(Yh guestFn_compute_contract_address)=true/\ heap_only(Yh guestFn_compute_create2_contract_address)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygbc {F}(s t:state 64 F)fn hp r: (fn=guestFn_compute_contract_address \/fn=guestFn_compute_create2_contract_address) ->code s=Yi ->Yn s hp ->Yn t hp ->evaluate(Yh fn,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C P T Run;apply fmap_ext;intro k.
destruct(decide(k=strlit "heap_ptr"))as[->|Ne];[exact(eq_trans T(eq_sym P))|].
destruct Ygbb as(Closed&A&B).
assert(Ok:forallb(Qag.entry_ok k allow)(functions guestAst)=true).
{ apply forallb_forall;intros item I;pose proof(proj1(forallb_forall _ _)Closed item I)as H.
unfold Ygba in H;unfold Qag.entry_ok;apply orb_true_iff in H;apply orb_true_iff.
destruct H as[H|H];[now left|right;now apply YgbZ]. }
exact(Yao k allow Ok(Yh fn,s)C(YgbZ k Ne(Yh fn)ltac:(destruct Kind as[->| ->];assumption))r t Run).
Qed.
End Qbdd.
Module Qbde.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.
Import QaD1 QaB QT Qb1R Qb1T Qb1W QU Qbg Qoe Qaa Qex QaQ QaY Qfe QgF QcB QaN Qax Qda QqD Qgh QN Qa1 QRl QgI Qae Qak Q1N Q1M QaA Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Ygbd(frame:heap_assertion)(base:word 64):=forall a,cells frame a ->w2n a+8<=w2n base \/w2n Yy<=w2n a.
Theorem Ygbe {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame h ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yeel,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Yeer)in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yey in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yac h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(Yees b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yac h(n2w 32)));lia.
- unfold YzR,YiR,Yok;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
Lemma Ygbf {F}(s t:state 64 F)buf width:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(Yeev,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n buf \/w2n buf+18<=w2n a ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s Yeen=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold Yeen;cbn[eval extra.OPT_MMAP];rewrite(Ybj _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[Yeen;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybgk st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k&K&_&G&Mem)end.
split;[exact G|intros a L;apply Mem;lia].
Qed.
Theorem Ygbg {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yeeu,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Measure&Next& ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as<-.
rewrite C in Look;pose proof(YbEU YbEV YbEW(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbFK entry z payload result C L Measure)as(width&Small& ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaG Yeev _ _ _ _ eq_refl Next)as(u&Store&Tail).
destruct(Ygbf b u buf width Cb ltac:(apply Yat;[discriminate|exact Buf])ltac:(apply YaS)Small BufRoom Store)as(G&Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(Yil _ _ _ _ Store)as Loc.
apply(Ygbe u last h mark out st pad frontier ret frame).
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
- apply(holds_local frame(memory b) (memory u));[intros a A;apply Keep;specialize(Low a A);lia|].
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
Theorem Ygbh {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n p<=w2n buf+30 ->w2n p+9<=dimword 64 ->w2n buf+64<=w2n h -> (forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yef1,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaG Yeez _ _ _ _ eq_refl Run)as(v&Call&Rest).
destruct(YaG cursor_advance _ _ _ _ eq_refl Rest)as(u&Advance&Pay).
assert(Emit:evaluate(Y24(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq Yeez cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbEt s u p(loc "nonce")C P Pr Emit)as(n&Bound&NextP&G&Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val&last&Sub&Tail& ->).
destruct(Yyk _ _ _ _ Sub)as(payload& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
apply(Ygbg b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yn u h);unfold Yn;rewrite G;exact Hp.
- change(Yb5 u st pad frontier);unfold Yb5;rewrite G;exact Layout.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybg(strlit "buf") (Y24(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaS.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybg(strlit "out") (Y24(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybg(strlit "mark") (Y24(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(holds_local frame(memory s) (memory u));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.
Theorem Ygbi {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yef2,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Encode&Next& ->).
set(p:=(buf+n2w 9)%w)in*.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEs entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k&Bound& -> &G&Writes).
change(1<=k<=21)in Bound.
destruct(YaG cursor_advance _ _ _ _ eq_refl Next)as(u&Advance&Tail).
destruct(YbFE s z u p k P Advance)as(NextP&Gu&Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
apply(Ygbh u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yn;rewrite Glob;exact Hp.
- unfold Yb5;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybg(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybg(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite(Ybg(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Mark].
- rewrite Mu;apply(holds_local frame(memory s) (memory z));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.
Theorem Ygbj {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame hp ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK L0)as ->.
destruct(YmR(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(Yd8 a z(n2w 64)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yn s base)in At;unfold Yn in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yac hp(n2w 64))in*;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&end_&V&Tail& ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaS.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybj _ _ _ _ Buf)in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in*end.
apply(Ygbi u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yn;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb5;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yat;[discriminate|exact Buf].
- apply YaS.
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
End Qbde.
Module Qbdf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.
Import QHh QaB Qbde QT Qb1R QU Qbg QaQ QpL QVE QaY Qfe QgF QcB Qax Qda QN Qae Qdh Qad QaGG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Ygbk:=match find_binding(strlit "h")(Yh guestFn_compute_create2_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Ygbl:=match Ygbk with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Ygbm:=discard "keccak256"[loc "buf";Const(n2w 85);loc "h"].
Lemma Ygbn:Ygbk=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Ygbl/\ Ygbl=Seq Ygbm(Seq Yeeq(YbW4(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem Ygbo {F}(s t:state 64 F)ret st pad h out mark frame:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->YzR frame st pad h ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Ygbl,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 Ygbn)in Run.
destruct(YaG Ygbm _ _ _ _ eq_refl Run)as(u&Hash&After).
destruct(YaG Yeeq _ _ _ _ eq_refl After)as(v&Copy&Done).
unfold YbW4 in Done;destruct(YaG(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z&Release&Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ybx0 s u _ _ _ C Hash)as(len&Len).
pose proof(Ybng s u(loc "buf") (Const(n2w 85)) (loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(Yil _ _ _ _ Hash)as Lu;pose proof(Yil _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(YbVx v z mark Cv Mv Release)as(_&Mem&G).
apply YbW5 in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YbIs u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ygbp {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame h ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Ygbk,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Ygbn)in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yey in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yac h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(Ygbo b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yac h(n2w 32)));lia.
- unfold YzR,YiR,Yok;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End Qbdf.
Module Qbdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.
Import QaB Qbde Qbdf QU Qaa QaQ QVE QaY Qfe QgF QCw QcB Qbe Qda ProtectedGlobal QN Qae QT1 Qad QaGG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma Ygbq {F}(s t:state 64 F)args:code s=Yi ->evaluate(discard "memcpy" args,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_ext;intro key.
assert(K:routine_keeps_global key 3(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(Yuj key 3)(discard "memcpy" args)K s t None C E).
Qed.
Definition Ygbr:=StoreByte(loc "buf")(Const(n2w 255)):prog 64.
Definition Ygbs:=discard "memcpy"[increment(strlit "buf")(n2w 1);loc "addr";Const(n2w 20)].
Definition Ygbt:=discard "memcpy"[increment(strlit "buf")(n2w 21);loc "salt";Const(n2w 32)].
Definition Ygbu:=discard "keccak256"[loc "code";loc "n";increment(strlit "buf")(n2w 53)].
Definition Ygbv:=Seq Ygbr(Seq Ygbs(Seq Ygbt(Seq Ygbu Ygbk))).
Lemma Ygbw {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+96<=w2n h -> (forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame buf ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Ygbv,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Cap Layout Buf Out Mark Room Size High Low Sep Own Run.
unfold Ygbv in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ygbr,s))as[[o|]u]eqn:Byte;[injection Run as ->_;exact(False_rect _(Ydp3 _ _ _ _ _ Byte))|].
rename Run into R1.
destruct(YaG Ygbs _ _ _ _ eq_refl R1)as(v&Addr&R2).
destruct(YaG Ygbt _ _ _ _ eq_refl R2)as(w&Salt&R3).
destruct(YaG Ygbu _ _ _ _ eq_refl R3)as(x&Hash&Tail).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Byte)C)as Cu.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Addr)Cu)as Cv.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Salt)Cv)as Cw.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cw)as Cx.
destruct(YG3(loc "buf") (Const(n2w 255))s u buf(w2n buf)1 Buf ltac:(lia)Byte)as(Lu&Gu&Wu).
pose proof(eq_trans(Yil _ _ _ _ Addr)Lu)as Lv.
pose proof(eq_trans(Yil _ _ _ _ Salt)Lv)as Lw.
pose proof(eq_trans(Yil _ _ _ _ Hash)Lw)as Lx.
pose proof(eq_trans(Ygbq _ _ _ Cu Addr)Gu)as Gv.
pose proof(eq_trans(Ygbq _ _ _ Cv Salt)Gv)as Gw.
pose proof(eq_trans(YfP0 _ _ _ _ Cw Hash)Gw)as Gx.
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact Buf).
assert(Bv:Ya v(strlit "buf")buf)by(unfold Ya;rewrite Lv;exact Buf).
assert(Bw:Ya w(strlit "buf")buf)by(unfold Ya;rewrite Lw;exact Buf).
pose proof(w2n_lt h)as Hlim.
assert(P1:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
assert(P2:w2n(buf+n2w 21)%w=w2n buf+21)by(apply Yq;lia).
assert(P3:w2n(buf+n2w 53)%w=w2n buf+53)by(apply Yq;lia).
pose proof(copy_call_range u v _(loc "addr") (Const(n2w 20))_ 20 Cu(Ybj _ _ _(n2w 1)Bu)eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Addr)as Wv.
pose proof(copy_call_range v w _(loc "salt") (Const(n2w 32))_ 32 Cv(Ybj _ _ _(n2w 21)Bv)eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Salt)as Ww.
apply(Ygbp x t h mark out st pad frontier ret frame);[exact Cx| |exact Cap| | | |exact Room|exact High| |exact Sep| |exact Tail].
- unfold Yn;rewrite Gx;exact Hp.
- unfold Yb5;rewrite Gx;exact Layout.
- unfold Ya;rewrite Lx;exact Out.
- unfold Ya;rewrite Lx;exact Mark.
- intros a A;specialize(Low a A);lia.
- destruct(Ybx0 w x _ _ _ Cw Hash)as(n&Nn).
assert(K:Yb5 w st pad frontier)by(unfold Yb5;rewrite Gw;exact Layout).
destruct K as(St&Pad&As&Ap&Left&Right);pose proof(w2n_lt frontier).
refine(Ybng w x _ _ _ st pad(buf+n2w 53)%w n Cw St Pad(Ybj _ _ _ _ Bw)Nn As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash frame _ _).
+unfold YzR,YiR,Yok;repeat split;intros a A[L R];specialize(High a A);specialize(Low a A);lia.
+apply(holds_local frame(memory s) (memory w));[|exact Own].
intros a A;specialize(Low a A);rewrite Ww,Wv,Wu;[reflexivity|lia..].
Qed.
End Qbdg.
Module Qbdh.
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
Import Qbdc Qbdd Qbde Qan Qfe QN QatS Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Y4N(hp a:word 64):Prop:=w2n YG<=w2n a/\ (w2n a+8<=w2n hp \/w2n Yy<=w2n a).
Theorem Ygbx:YgbX guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Floor Room Cap Out Run.
set(frame:=Ye84(Y4N hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygbj e z stop hp YcZ YcY YG ret frame C H Cap Layout Out Fit ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y4N hp a)in A;unfold Y4N in A;lia)ltac:(intros a A D;change(Y4N hp a)in A;unfold Y4N in A;unfold Yok in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygbc e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,Y4N hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold Y4N in Keep;change(w2n Yy)with scratchStart in*;intros;apply Keep;lia.
Qed.
End Qbdh.
Module Qbdi.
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
Import Qbdc Qbdd Qbde Qbdg Qbdh QT QU Qbg Qan Qex QaQ Qfe QcB Qax Qgh QN QatS Qae Qak Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem Ygby {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->Ygbd frame hp ->YiR(cells frame)(Yok(w2n out)20) ->holds frame(memory s) ->evaluate(Yh guestFn_compute_create2_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK L0)as ->.
destruct(YmR(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(Yd8 a z(n2w 96)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yn s base)in At;unfold Yn in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yac hp(n2w 96))in*;change(w2n hp+96<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
apply(Ygbw b last hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yn;change(globals b)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb5;change(globals b)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply YaS.
- repeat(apply Yat;[discriminate|]);exact Out.
- unfold b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- exact Space.
- exact High.
- exact Low.
- exact Sep.
- change(memory b)with(memory z);rewrite Mem;exact Own.
- exact Next.
Qed.
Theorem Ygbz:YgbX guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Floor Room Cap Out Run.
set(frame:=Ye84(Y4N hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygby e z stop hp YcZ YcY YG ret frame C H Cap Layout Out Fit ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y4N hp a)in A;unfold Y4N in A;lia)ltac:(intros a A D;change(Y4N hp a)in A;unfold Y4N in A;unfold Yok in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygbc e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,Y4N hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold Y4N in Keep;change(w2n Yy)with scratchStart in*;intros;apply Keep;lia.
Qed.
End Qbdi.
Module Qbdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbf Qbdi Qbdh QbdG QbdD QBv QXZ QbdJ QbdE QLV Qag QU Qb3w Qmv Qwr Qan Qbl QcB Q6b QaM QQ Qbc Qac QJ QmQ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Definition Ygc0 second:=Yek5(YYr second).
Definition ca_fn second:=if second:bool then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Definition Ygc1 second:=match Ygc0 second with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition ca_rest second:=match Ygc0 second with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma Ygc2 second:Ygc0 second=Seq(panLang.Call(Some(None,None))(ca_fn second)(Ygc1 second))(ca_rest second) /\ fills_output(strlit "ca")(n2w 24)(ca_fn second)(Ygc1 second)=true/\ arithmetic_read_only(arithmetic_reader 5)(before_mark YjM(ca_rest second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.
Theorem Ygc3(en u:S)ca second:let stop:=Yac ca(n2w 24)in mapped en ->Scratch en ->Yn en stop ->w2n YG<=w2n ca ->w2n ca+24<=w2n stop ->w2n stop<=w2n Yy ->Ya en(strlit "ca")ca ->caller_path YjM(YEp second)u(Ygc0 second)en ->writer_cells en u ca.
Proof.
intros stop M ScratchEn Hp Floor Room Cap Key Path.
destruct(Ygc2 second)as(Shape&Fill&Check).
rewrite Shape in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(mid&Write&Tail).
destruct(YBE _ _ _ _ _ Tail)as(last&End&SF).
pose proof(YI _ _ _ _ Write M)as Mm.
pose proof(YdJ _(Yb3 5)_ Check mid last _(proj1 Mm)End)as Same.
assert(Mem:memory u=memory mid)by(exact(eq_trans(eq_sym(f_equal(@memory _ _)SF))(f_equal fst Same))).
assert(Gl:globals u=globals mid)by(exact(eq_trans(eq_sym(f_equal globals SF))(f_equal snd Same))).
unfold writer_cells;rewrite Mem,Gl.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock en=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en(ca_fn second)(Ygc1 second)p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
destruct(Ygal en _ _ _ _ ca p l sh(proj1 M)Fill Key Ent)as([(Bad&_)|(_& [(_& ->)|(_& ->)])] &Dest).
- vm_compute in Bad;discriminate Bad.
- exact(Ygbx(set_locals l(dec_clock en))z ca stop val M ScratchEn Hp(YmB ca _)Floor Room Cap Dest Body).
- exact(Ygbz(set_locals l(dec_clock en))z ca stop val M ScratchEn Hp(YmB ca _)Floor Room Cap Dest Body).
Qed.
Theorem Ygc4(h u prior pre:S)ca second:mapped h ->Scratch h ->caller_path YjM(YEp second)u(creation_body second)h ->evaluate(creation_cut true second,h)=(None,prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yn prior ca ->w2n YG<=w2n ca ->w2n ca<=w2n Yy ->Yn pre(Yac ca(n2w 24)) /\ (forall q,w2n YG<=w2n q ->w2n q+8<=w2n ca ->memory pre q=memory prior q) /\ (forall q,scratchStart<=w2n q ->memory pre q=memory prior q).
Proof.
intros M ScratchH Path Cut Exec Hp Floor Bound.
destruct(Ygac h u second M Path)as(x&z&key&To&Ptr&Mem&New&Room&Limit&Tail&_&Visit).
destruct(YBE _ _ _ _ _ To)as(a&Ea&Fa).
rewrite Ygad,Cut in Ea;injection Ea as<-.
destruct(YBE _ _ _ _ _ Path)as(b&Eb&Fb).
change(evaluate(creation_prefix second,h)=(None,b))in Eb;rewrite Exec in Eb;injection Eb as<-.
assert(key=ca)by(exact(Ydo prior ca key Hp ltac:(unfold Yn;rewrite(f_equal globals Fa:globals prior=globals x);exact Ptr))).
subst key.
set(en:=set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z))in*.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Layout:Scratch en).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YWF(creation_body second)=true/\ keeps_key(strlit "keccak_pad")YWF(creation_body second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yaf _ _ Cs _ h _ en(proj1 M)(proj1 Q)Visit))as A.
pose proof(proj2(Yaf _ _ Cp _ h _ en(proj1 M)(proj2 Q)Visit))as B.
unfold Yb5;rewrite A,B;exact ScratchH. }
assert(Key:Ya en(strlit "ca")ca)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ygc3 en u ca second Me Layout New Floor(Room Bound)Limit Key Tail)as(G&Low&High).
split.
- unfold Yn;rewrite(f_equal globals Fb:globals pre=globals u),G;exact New.
- rewrite(f_equal memory Fb:memory pre=memory u),(f_equal memory Fa:memory prior=memory x),<-Mem.
split;assumption.
Qed.
End Qbdj.
Module Qbdk.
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
Import QbOy Qp2 QbTB QbTF QbTA QLt QI8 QZ QU QgH QdX QeY QdM Qee QaF Qaa QbBR QbD Q4N QaV Qbo QbDs QbE4 QbE7 QQ Qbu Qbc QBh Qay QoY QJ Qab Qaj Qey Qmi Qgz QY QaR QN QG Qao QdU QfP Qae Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Ygc5 {F}(a z:state 64 F)ev rec tail l(hp:word 64):=xinv ev rec tail l z/\ (forall b len,YeY z ev b len ->YeY a ev b len) /\ exists top,Yn z top/\ YgDA a z l(w2n hp)top.
Lemma Ygc6 {F}(a u out:state 64 F)root stack ev rec tail l(hp:word 64)exn:mapped u ->nested_frames root stack((ev,rec)::tail) ->Ygc5 a u ev rec tail l hp ->FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(Yxl,u)=(None,out) ->Ygc5 a out ev rec tail l hp.
Proof.
intros Mu N(Xu&Back&top&Htop&Origin)Er Handler.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Yf9y u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(Yiv u out exn(proj1 Mu)Er Handler)as(err&ls&u' &v& -> &Arg&Body&End).
set(entry':=set_locals ls(dec_clock u))in*.
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
destruct(Ypr entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys&Keep).
pose proof(YcS u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->Yfq ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; (destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
pose proof Xu as(_& ((tab&keys&nodes&ord&cp&size&stride&P136&_&Order&Log&Rb&Lh&_) &_) &_&L).
pose proof Order as(O1&O2&O3&O4&O5).
split;[exact Xo|split].
- intros b len Seg;apply Back;apply(YDb u out ev tab b len P136);[|intros i Ii|exact Seg].
+rewrite MemO;apply Keep;apply Gen;right;right;right;reflexivity.
+rewrite MemO;apply Keep;apply Gen;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- exists top;split.
+unfold Yn;rewrite GO,(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Htop.
+apply(YgDC a u out l _ top top Origin(N.le_refl _)).
destruct Log as(l0&d&n&c&Slot&_&_&Upper&_).
rewrite L in Slot;injection Slot as<-. specialize(Lh l L).
intros i Ii;unfold Yl;rewrite MemO;apply Keep;apply Gen;right;left.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ygc7 {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycx a bs tx msg fence first((ev,rec)::tail) ->Yn a hp ->w2n hp<=scratchStart -> (forall en owns,Yj en=Yj a ->Y7 en bs tx msg fence first owns ->YvQ en ev rec tail ->YHI en ev l hp(YfPU en hp bs tx msg owns tail)) ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdU a ev ->evaluate(Yz,a)=(None,out) ->Ygc5 a out ev rec tail l hp.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>Ygc5 a z ev rec tail l hp).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(X&Back&top&Htop&O).
split;[apply(YfR x y root stack ev rec tail l N);[change(Yx(Yj y)=Yx x);rewrite SF;reflexivity|exact(f_equal(@memaddrs 64 F)SF)|exact X]|].
split;[intros b len Seg;apply Back;change(YeY(Yj x)ev b len);rewrite<-SF;exact Seg|].
exists top;change(Yn(Yj y)top/\YgDA a(Yj y)l(w2n hp)top);rewrite SF;auto. }
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQS en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YfR a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaH in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y75 en ev rec l en).
{ split;[exact(conj Sen(Yfzy en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Yoc a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(Yib a en _ _ _ _ _ _ Mem G Dom Be C)as(owns&Ren&Res).
pose proof(YgDP start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(YfQO en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgDB|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init)Body Lf)as((Xz&Bfz&Baz& (Fz&Ff) &Kb&Kt&Dz&Bez&stop&Hst&Ast&Sp) & (_&_&_&_&_&top&_&Origin&d&n&c&Htop&_)).
split;[exact Xz|split].
- intros b len Seg;change(YeY(Yj a)ev b len);rewrite<-SFa.
destruct Pen as((tab&keys&nodes&ord&cp&size&stride&P136&_) &_).
destruct(Ff ev rec(or_introl eq_refl)tab P136)as(K136&Kh).
exact(YDb en zz ev tab b len P136 K136 Kh Seg).
- exists top;split;[exact Htop|].
change(YgDA(Yj a)zz l(w2n hp)top);rewrite<-SFa;exact Origin. }
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof(Pcl z u eq_refl(Transfer z _ Run eq_refl))as U.
assert(Mu:mapped u)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
exact(Ygc6 a u out root stack ev rec tail l hp exn Mu N U Er Handler).
Qed.
Theorem Ygc8 {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycx a bs tx msg fence first((ev,rec)::tail) ->Yn a hp ->w2n hp<=scratchStart ->Ykl a bs tx msg fence first ev ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdU a ev ->evaluate(Yz,a)=(None,out) ->Ygc5 a out ev rec[]l hp.
Proof.
intros C H Hi Res Ms Site Range Fetch M N X Bf Ba H16 G64 Gas Al Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct X as(S& (A&_) &B&L).
assert(X:xinv ev rec[]l a).
{ split;[exact S|split;[|exact(conj B L)]].
split;[exact A|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]. }
assert(C0:Ycx a bs tx msg fence first[(ev,rec)]).
{ destruct C as(owns&Rt&Keep);exists owns;split;[exact Rt|].
intros p r[I|[]];exact(Keep p r(or_introl I)). }
refine(Ygc7 start a out rec[]ev rec[]l op gas height bs tx msg fence first hp C0 H Hi _ Ms Site Range Fetch M(single_frame ev rec Fe Gap)X Bf Ba H16 G64 Gas Al Call).
intros en owns Eq Rt Pen.
refine(YgDb en ev rec[]l bs tx msg fence first hp owns Pen _(Yta a en _ _ _ _ _ _ Eq Res)_ Rt _ Hi).
- change(Yl(Yj en)ev 88=panSem.Word l);rewrite Eq;exact L.
- intros l0 d c _ _ _ _ _ p r b len[].
- change(Yn(Yj en)hp);rewrite Eq;exact H.
Qed.
End Qbdk.
Module Qbdl.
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
Import Qbdk QI8 QbZ QeR QaR Qnc QZ Qae Qat.
Open Scope N_scope.
Import ListNotations.
  Lemma Ygc9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data len:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n data ->24<=len ->w2n data+len<=w2n stop ->w2n msg+176<=w2n data/\exists owns,Y7 t bs tx msg fence first owns/\owns data len.
Proof.
intros(_&_&_&_&_&_&MF&FH&_&_&_&_&_&G&_) (Pt&Al&Lim&B&T&Fm&M&H&Bs&Ts&Bl&Tr&Wa& (Ready&Peer) &Nd&_)Low Size End.
split;[lia|].
exists(fun b k=>b=data/\k=len);split;[|auto].
exists stop,old,fresh,warm;do 13(split;[assumption|]).
split.
- split;[|exact Peer]. intros r I;split;[exact(proj1(Ready r I))|].
intros b k c m(-> & ->)Seg;right.
pose proof(YSc s hp r c m(proj1(proj1 G r I))Seg);lia.
- split;[exact Nd|]. intros b k(-> & ->);lia.
Qed.
Lemma YgcA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm ev rec l:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->Ycb s t bs tx msg fence first ->Yl s ev 88=panSem.Word l ->Ykl s bs tx msg fence first ev ->Ygc5 s t ev rec[]l hp ->Yl s l 16<>panSem.Word(n2w 1) ->Ykl t bs tx msg fence first ev.
Proof.
intros Before After Keep L Res((_&_&_&Slot) &_&top&Ptr&O)Big l0 data c L0 D C Small Low.
rewrite Slot in L0;injection L0 as<-.
destruct(O data c D C Small)as[(D0&C0)|(Floor&Span&_& [Size|Tiny])];[| |contradiction].
- destruct(Res l data c L D0 C0 Small Low)as(A&owns&Rt&R).
split;[exact A|exists owns;exact(conj(Keep owns Rt)R)].
- pose proof(proj1 After)as H. unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exact(Ygc9 s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data(8*c)Before After Floor ltac:(lia)Span).
Qed.
Import Qmj.
Lemma YgcB {F}(s t:state 64 F)ev rec l hp:Yl s ev 88=panSem.Word l ->Ygc5 s t ev rec[]l hp ->forall b len,YcF t ev b len ->YcF s ev b len \/w2n hp<=w2n b.
Proof.
intros L((_&_&_&Slot) &Back&top&_&O)b len[Del|(l0&c&S&D&C&Small&Low&E)].
- left;left;exact(Back b len Del).
- rewrite Slot in S;injection S as<-.
destruct(O b c D C Small)as[(D0&C0)|(Floor&_)];[|now right].
left;right;exists l,c;auto 8.
Qed.
Lemma YgcC {F}(s t:state 64 F)ev rec l hp r:Yl s ev 88=panSem.Word l ->Ygc5 s t ev rec[]l hp -> (forall c k,YV r c k ->w2n c+k<=w2n hp) ->Yau(YcF s ev)r ->Yau(YcF t ev)r.
Proof.
intros L Range Below Old b len c k P Seg.
destruct(YgcB s t ev rec l hp L Range b len P)as[Prev|Low].
- exact(Old b len c k Prev Seg).
- right;specialize(Below c k Seg);lia.
Qed.
End Qbdl.
Module Qbdm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBv QXZ Qbdj Qbdl QbdE Qmv Qwr Qan QcB Q6b QaM Qlb QUO QeR QQ Qbc QeU QaR QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Import alignment.
Theorem YgcD(h u prior pre:S)ca second bs pl rows n bo arr tx log builder msg fence first:mapped h ->Scratch h ->caller_path YjM(YEp second)u(creation_body second)h ->evaluate(creation_cut true second,h)=(None,prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yn prior ca ->w2n ca+24<=w2n(Yac ca(n2w 24)) ->w2n YG<=w2n bs ->Yff prior bs pl rows n bo arr tx log builder msg fence first ->Yff pre bs pl rows n bo arr tx log builder msg fence first ->exists owns,Y7 pre bs tx msg fence first owns/\owns ca 24.
Proof.
intros M ScratchH Path Cut Exec Hp Room Floor Ix Now.
destruct(YCH prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L&_).
pose proof(Ydo prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
destruct(Ygc4 h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(((endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_) &_) &_).
pose proof(Ydo pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YKF prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)) (YuH prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(Ysg prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yac ca(n2w 24))old fresh warm L New(YmB ca _)ltac:(lia) (eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
exact(proj2(Ygc9 prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yac ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)).
Qed.
End Qbdm.
Module Qbdn.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qae QBp QdJ Qwr Qae9 Q6C Qbv Qat QZ.
Open Scope N_scope.
  Definition YgcE {F}(s:state 64 F)tab ca:=YbZq(load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80))ca.
Lemma YgcF {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b ca:Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yn s ca ->YgcE s(load_table(memory s)ev 168)ca.
Proof.
intros(Tables& (floor&Rows) &A&B)Hp.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
pose proof(Ydo s ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
rewrite<-Pa;unfold YgcE,YbZq,load_table.
unfold Yl in Order,Cap;rewrite Order,Cap;cbn[theWord].
rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt ca);lia);exact End.
Qed.
Lemma YgcG {F}(s t:state 64 F)tab ca hp:YgcE s tab ca -> (forall i,i=48 \/i=80 ->Yl t tab i=Yl s tab i) ->aligned 3 ca ->Yn t hp ->w2n ca+20<=w2n hp ->YyJ t tab ca.
Proof.
intros Above Keep Align H Room.
exists hp;split;[exact H|left;right;split;[|auto]].
unfold YgcE,load_table in*;unfold Yl in Keep.
rewrite(Keep 48(or_introl eq_refl)),(Keep 80(or_intror eq_refl));exact Above.
Qed.
End Qbdn.
Module Qbdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbdG QBv QXZ QbdE Qmv Qwr Qan QcB Q6b QaM QQ Qbc QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Import Qbdj Qbdn QdJ QBp Qap Qbh Qbv Qaa QZ Qae9 Qat.
Import alignment.
Theorem YgcH(h u prior pre:S)ca second bs pl rows n bo arr tx log builder msg fence first ev a b:mapped h ->Scratch h ->caller_path YjM(YEp second)u(creation_body second)h ->evaluate(creation_cut true second,h)=(None,prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yn prior ca ->w2n ca+24<=w2n(Yac ca(n2w 24)) ->YH ev ->w2n YG<=w2n bs ->Ydk prior bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs<=w2n(load_table(memory prior)msg 152) ->Yn pre(Yac ca(n2w 24)) /\ YyJ pre(load_table(memory pre)ev 168)ca.
Proof.
intros M Layout Path Cut Exec Hp Room Fr Floor Link Handle.
pose proof(YgcF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Hp)as Above.
destruct Link as(Tables& (floor&Rows) &A&B).
destruct(YGI prior bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
pose proof(Ydo prior ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(Base&Width&Wide&Contents).
destruct(YcE prior ca _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite<-A,<-Pa in Handle.
destruct(Ygc4 h u prior pre ca second M Layout Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
assert(Eq:load_table(memory pre)ev 168=load_table(memory prior)ev 168).
{ unfold load_table;rewrite High;[reflexivity|].
destruct Fr as(L&R&_);change(w2n ev+280<=2965299200)in R.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Eq;split;[exact New|].
refine(YgcG prior pre _ ca _ Above _ Al New _).
- intros i J;unfold Yl;rewrite<-Pa;apply Low;rewrite Yq by(pose proof(w2n_lt ca);lia);lia.
- lia.
Qed.
End Qbdo.
Module Qbdp.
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
Import Qao Qay QT QN.
Open Scope N_scope.
Import QU QZ Qap Qa2 Qpy Qa7 QpT QJ QaM.
Import extra.
Import alist.
Import QkZ QSt.
Theorem YgcI {F}(s t:state 64 F)ev empty:code s=Yi ->Ya s(strlit "empty")empty ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YE0,s)=(None,t) ->Yl t ev 216=Word(n2w 0).
Proof.
intros Code Local Ev Empty E.
destruct(Yaz YA YE0 s)as(k&W).
destruct(YCb s t _ _ k E W)as(vs&p&ls&sh&rv&z&j&Args&L&Body&_& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Local in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct(_&&_)%bool eqn:Valid in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(YdfY entry z ev rv)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End Qbdp.
Module Qbdq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcU QbcX QbcT QZ Q6Z QU Qkq Qb3w QbQ QaG QaM Qbc QN Qaeh Qbdp.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Lemma YgcJ(en x:S)ev:code en=Yi ->YF en ev ->empty_word en ->caller_path account_mark sender_site x Yby en ->Yl x ev 216=panSem.Word(n2w 0).
Proof.
intros C Ev(w&Empty)Path.
rewrite YgYd in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdIM _ _ _ _ _ Guard)as ->.
destruct(YYu _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YYu _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&Emp&P2).
destruct(Qb3w.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YYu _ _ _ _ _ _ _ _ P3 eq_refl)as(m&Read&P4).
destruct(YYu _ _ _ _ _ _ _ _ P4 eq_refl)as(v&ReadAddr&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
change(FLOOKUP(globals en)(strlit "evm_empty")=Some empty)in Emp.
rewrite Empty in Emp;injection Emp as<-.
refine(YgcI(set_var(strlit "empty")(ValWord w)(set_var(strlit "call_data")cd en))y ev w C _ Ev Empty Clear).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbdq.
Module Qbdr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbc7 QXj QbX9 QI8 QbZ Qb2 QZ QaQ QBa QfB Qbu Qap Qaa Qoa Qbv QbJ Qa2 Qs7 Qbc8 QbcD QbcF QqS QbYS QEF Qgp Qvj QaG.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YCU(s t:S)ev(top:word 64):Prop:=Yp3 s t ev/\record_words s t top/\ (forall l,Yl s ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yl t l i=Yl s l i) /\ forall i,List.In i[88;112;168;176] ->Yl t ev i=Yl s ev i.
Lemma YgcK(s t:S)ev top bs tx msg fence first:YCU s t ev top ->YH ev ->YcG s ev top ->Ycb s t bs tx msg fence first ->Ykl s bs tx msg fence first ev ->Ykl t bs tx msg fence first ev.
Proof.
intros(_&_&Keep&Slots) (_&Roof&_) (tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Pres R.
intros l' a c Slot Ptr Cap Small Low.
rewrite(Slots 88(or_introl eq_refl)),L in Slot;injection Slot as<-.
rewrite(Keep l L)in Ptr,Cap by auto.
destruct(R l a c L Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.
Lemma YgcL(s t:S)ev top tail root stack child next bs tx msg fence first:YaC s ev top tail ->YaC t child next((ev,top)::tail) ->nested_frames root stack((ev,top)::tail) ->YzI s tail ->YCU s t ev top ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) ->YgWp t bs tx msg fence first ev next ->Yz8 t ev msg bs ->Yqz bs tx msg fence first s ->Yqz bs tx msg fence first t.
Proof.
intros Cs(At&Bt&Ct)N Full(Hi&Keep&_&Slots)Pres Msg Ready Loc Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(YmQ t child next _ Ct _ Ch)as Eq;injection Eq as<-.
destruct Edge as[New|Edge];[injection New as<- <-;exact(conj Ready Loc)|].
destruct(YaK _ _ _ N)as(((_&Top&_) &Space&_) &_).
change scratchEnd with 2965299200 in Top.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))as((Links&Out&R) &pm&addr&Slot&Field&Key&Place).
destruct(YgXG root stack ev top tail rec p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymh _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yl t p i=Yl s p i).
{ intros i Small;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+unfold Ybi,load_table in Links|- *;unfold Yl in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+split;[|exact(YgXH s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
*apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
*destruct Pos as[->|Up];[apply Keep;cbn in Off;lia|].
apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
Theorem YgcM(s t:S)ev top tail root stack child next bs tx msg fence first:YaC s ev top tail ->YaC t child next((ev,top)::tail) ->nested_frames root stack((ev,top)::tail) ->YzI s tail ->Ybi s ev msg ->YcG s ev top ->Ykl s bs tx msg fence first ev ->YCU s t ev top ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (YgC s tx ->YgC t tx) ->holds(suspended_output ev next)(memory t) ->Yz8 t child msg bs -> (Yl t next 16=panSem.Word(n2w 2) ->Yl t child 112=Yl t next 40) ->YEu bs tx msg fence first s ->YEu bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag(Loc&Marks&Saved&Creation).
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Obs:Yeu s t ev top).
{ intros a([(i&Small& ->)|High] &_);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj(Mark Marks)(conj(YgcL s t ev top tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved) (YgXc s t ev top tail root stack child next C N Ct Obs(Slots 112 ltac:(cbn;tauto))Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold YF in E,A;rewrite A in E;injection E as<-;exact Target.
- refine(conj _(conj Out(YgcK s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybi,load_table in Links|- *;unfold Yl in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
End Qbdr.
Module Q18.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qoa Qbdr QZ Qaa Qap QfB.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yqc(s:S) (ev rec:word 64):Prop:=forall l,Yl s ev 88=panSem.Word l ->w2n rec<=w2n l/\w2n l+24<=w2n ev.
Lemma YVY(s t:S)ev rec:YCU s t ev rec ->Yqc s ev rec ->Yqc t ev rec.
Proof.
intros(_&_&_&Slots)Log l P;rewrite(Slots 88(or_introl eq_refl))in P;exact(Log l P).
Qed.
Lemma YRT(s:S)ev rec:YcG s ev rec ->Yqc s ev rec.
Proof.
intros(tab&k&n&o&cap&size&stride&_&_& (A&B&C&D&E) & (p&data&count&mx&L&_&_&Room&_) &Lower&Above&_)l P.
pose proof(Above l P);rewrite L in P;injection P as<-;lia.
Qed.
  Lemma YgcN(s t:S)ev rec(sp:word 64):YH ev ->w2n rec+104<=w2n ev ->w2n sp<=w2n rec ->Yqc s ev rec -> (forall a,w2n sp<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory s a) ->YCU s t ev rec.
Proof.
intros(_&Roof&_)Gap Below Log Keep.
change(w2n ev+280<=2965299200)in Roof.
assert(Low:forall(p:word 64)i,w2n rec<=w2n p ->w2n p+i<w2n ev ->Yl t p i=Yl s p i).
{ intros p i A B;unfold Yl;apply Keep.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off I E;apply(f_equal(@w2n 64))in E.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia. }
repeat split.
- intros a H;apply Keep;[lia|intros off I;apply YdE0;[exact H|cbn in I;lia]].
- intros i I;apply Low;lia.
- intros l P i I;destruct(Log l P);apply Low;lia.
- intros i I;unfold Yl;apply Keep.
+rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+intros off J Eq;apply(f_equal(@w2n 64))in Eq;cbn in I,J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q18.
Module Qbds.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QeG FrameIterationWork Qa3 Qay QT Qab QaM.
Open Scope N_scope.
Import Qa57 QN QJ QsU QSF QbM.
Import panLang.
Import panProps.
Import extra.
Import Qap.
Local Opaque evaluate source_work Yi.
Import QCu Qap.
Definition YgcO:=match snd YxW with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition call_data_exp:=match snd YxW with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example capture_child_scratch:snd YxW=Dec(strlit "call_data")One call_data_exp(DecCall(strlit "child_mark")One(strlit "scratch_mark")[]YgcO).
Proof. reflexivity. Qed.
End Qbds.
Module Qbdt.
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
Import QcA Qji QZ Q6Z QpT QU QsU Qmv Qap Qam Qt9 Qbds QaN QaM Qly QJ Qab Qaj Qa5 QN Qa1 Qlk Qm9 QaA Qpo Qbdp.
Open Scope N_scope.
Lemma YgcP {F}(s t:state 64 F)ev empty keys: (forall key,List.In key keys ->framed key YE0=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists u last,reached Ybn s(snd YxW)u/\ evaluate(snd YxW,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ YCO keys s u/\ Yj t=Yj last/\ globals u=globals s/\Yl u ev 216=panSem.Word(n2w 0) /\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdO _ _ _ _ _(YnG YE0 eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YVy(snd YxW),u)=(Some(panSem.Return(ValWord(n2w 1))),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YVy,u))as[[r|]mid]eqn:Guard.
{ injection Tail as -> ->;discriminate(YapV _ _ _ Guard). }
destruct(YapU _ _ Guard)as(-> &_).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member)as(Fk&Kmsg&Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(Ybg key YE0 Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G(conj(YgcI x y ev empty Code Local Ev Empty Clear)Foot))].
Qed.
Theorem YgcQ {F}(s t:state 64 F)ev empty keys:prefix_target child_msg_mark keys(snd YxW)=Some child_msg_site -> (forall key,List.In key keys ->framed key YE0=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s child_msg_site v/\ evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO keys s v/\globals v=globals s/\ Yl v ev 216=panSem.Word(n2w 0) /\ (forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya v(strlit "child_mark")sp) /\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YgcP s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Zero&Foot).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yi)by(rewrite(YlT _ _ _ _ At);exact C).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yl;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp Sp.
rewrite capture_child_scratch in Path.
destruct(YYu _ _ _ _ _ _ _ _ Path eq_refl)as(arg&_&Next).
destruct(Yb5a child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []YgcO eq_refl Next)as(pc&ls&rt&val&mid& (vs&A&L&_) &B&Rest).
injection A as<-.
set(st:=set_var(strlit "call_data")arg u)in*.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))by(unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(YaMW _ _ _ _ _ _ _ _ _ Fn Hs L B)as(_&_& ->).
assert(Test:spine_keeps(strlit "child_mark")child_msg_mark YgcO=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest Test);apply YfQc.
Qed.
End Qbdt.
Module Qbdu.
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
Import QIw Qbdt Qvh Qlt Qqz QZ QmC QJo QU Qaa Qt9 QHd QaM QcZ Qax Qtj Qbr Qq8 QiX QJ Qab Qa5 QN Qlk Qbb Qer Qos Qa7.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition YgcR:=strlit "out_start"::strlit "caller"::strlit "to"::YdDi.
Theorem YgcS {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s Qt9.child_msg_site v/\ evaluate(Qt9.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO YgcR s v/\globals v=globals s/\ Yl v ev 216=panSem.Word(n2w 0) /\ (forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya v(strlit "child_mark")sp) /\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YgcQ;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem YgcT {F}(s t:state 64 F)ev rec tail empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yl site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mark")sp/\ YCO[strlit "out_start";strlit "out_size"]s site/\ Yl site ev 32=Yl s ev 32/\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymc s ->YiP site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YgcS s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Zero&Mark&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qt9.child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YI3(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3x(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YPx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yl v ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Frame;intros i In Eq;apply Qa7.YdI in Eq; [cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YTT(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbH _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yl endc ev 216=panSem.Word(n2w 0));unfold Yl;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Mark;now rewrite<-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold YgcR,YdDi;cbn;auto 10. }
split.
{ change(Yl endc ev 32=Yl s ev 32);unfold Yl;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgME v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YgcR;cbn;auto);assumption. }
intro Q;change(YiP endc m);eapply YdDr;[exact Cv|exact(YdDq s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qbdu.
Module Qbdv.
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
Import alignment.
Import SourceSemantics Parameters.
Import QIw Q18 Qbdr QZ QmC QU Qb1 Qap Qtj Qbr Qq8 QiX QJ Qab QN Qlk Qar Qbdu QaM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgcU(quiet:bool) (s t:S)ev rec:Prop:=exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yj t=Yj last/\YCU s site ev rec/\ (forall a,w2n a<scratchStart ->memory site a=memory s a) /\ (if quiet then YiP site m else True) /\transfer_arguments s site m/\ Yl site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mark")sp/\ YCO[strlit "out_start";strlit "out_size"]s site/\Yl site ev 32=Yl s ev 32.
Lemma YgcV(quiet:bool) (s t:S)ev rec:code s=Yi ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yqc s ev rec ->(if quiet then Ymc s else True) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YgcU quiet s t ev rec.
Proof.
intros C(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Fit&_)Fr Gap((Ev&_& (empty&Empty) &_) & (base&cap&top&_&_&T&B&_) &_)Log Quiet Run.
rewrite Sp in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:Ykn ev rec[])by(refine(conj Fr(conj Gap _));intros f I;inversion I).
destruct(YgcT s t ev rec[]empty C Ev Empty Ar Geo Run)as(site&last&m&fp' &sp' &R&Launch&Cm&Valid&Sp' &Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
assert(Q:if quiet then YiP site m else True)by(destruct quiet;[exact(Qt Quiet)|exact Logic.I]).
exists site,last,m,fp,sp.
refine(conj R(conj Launch(conj Cm(conj Valid(conj Sp(conj Fp(conj Low(conj High(conj B(conj G(conj Addr(conj Stor(conj Outer(conj _(conj _(conj Q(conj Args(conj Zero(conj Mark(conj Keys Len)))))))))))))))))))).
- apply(YgcN s site ev rec sp Fr Gap B Log);intros a H Ne;apply Older;auto.
- intros a H;apply Older;left;lia.
Qed.
Definition message_site:=YgcU true.
Definition YgcW:=YgcV true.
End Qbdv.
Module Qbdw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Q9A QbdS QbdR QbdY QbdT QSf QIP Qas QT Qli Qb1 Qan Qap QzY Qah Q8J QmL QQ Qba QeU Qac Qai QbG1 Qaq QJ Qab Qaj QlI QY QN QG QCO QAu Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Quiet.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition YgcX(h:S)f0 ev:Prop:=forall site x,reached(Ydu(Yh f0))h site x ->price_leaf site=true -> ~Ygb5 ev bs pl rows n bo arr tx log builder msg fence first site x.
Lemma YgcY input ctxt s0 k sys h f0 ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->YZ s ->YH ev ->YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Yff s bs pl rows n bo arr tx log builder msg fence first ->YgcX h f0 ev.
Proof.
intros D start main Sys Hit U P Time Floor Order Kind E Arena Fr Live Root Ix site x At Mark.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op& <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(price_route opcode Op)h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E) (conj(YMB bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena Live Root)Ix)). }
destruct(Ygb1 opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgbL input ctxt s0 k sys h mid x(Ygd opcode)YgI(YhS opcode) (YdFf opcode)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Floor Order(conj(proj1(proj2(Ygb4 opcode Op)))(ex_intro _ _(YddP opcode Op)))Mh Fr Js Orig Price Tail Mark).
Qed.
  Lemma YgcZ h f0 ev: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->forall u a site args x p ls rt val z,YH ev ->w2n u+104<=w2n ev ->QCm.Ye0 ev u a ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev u a x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev u a z.
Proof.
intros Kind Safe u a site args x p ls rt val z Fr Gap Cl Here At.
destruct(Yg4 YgI _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(q&R&H).
refine(Safe u a q args x p ls rt val z Fr Gap Cl H _).
destruct Kind as[->| ->];exact R.
Qed.
End Quiet.
End Qbdw.
Module Qbdx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbZ4 QbcG QbX9 Q9A Qbca QO0 QYw QbdR QXi Qbdw QHf QbZ2 QbZ3 QSf QL7 QbYx QE5 QbZG Qas QZ QT Qli Q0X QDc Qb1 Qap Qcf QbD QaE Qbo Qql QdJ QmL QQ Qf2 Qac Qaq QJ Qab Qaj QlI QN QG QCO Qak QAu QbST Qar Qa7 QEF QWb QeU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygca start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgcX bs pl rows n bo arr tx log buf msg fence first h f0 ev -> (forall site args x p ls rt v z,YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->record_words x z rec) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ync in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(Ydu(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgS0 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YhS opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgRT opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydu(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words s y rec)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly(YrM s x y rec Rx Kp)).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz(YrM s x z rec Rx Kp)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbdx.
Module Qbdy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD QXh QbIR QbIQ QbIM Qs6 Qas Qgu QZ QT QU Qkq QoG Qaw Qan Qaa QP6 Qc0 QbD Qah QrX Qf8 QaV Qbo QtB QdE QQ QbF Qba Qbu Qfx Qac Qai QJ Qec Qaj QY QN Qkc QG QdU Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem Ygcb input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yad h ev ->Yad t ev.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Buf.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_&_&Done)|(u1&l1&_&S1&M1&B1&_&Keep1&_&R1&F1)];[exact(Done Buf)|apply(Yem l1 t ev(f_equal(@Yx _)F1))].
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&_&Keep2&A2&_&R2&F2);apply(Yem l2 l1 ev(f_equal(@Yx _)F2)).
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_&_&Done)|(u3&l3&c&S3&M3&B3&_&Keep3&Loc3&R3&F3)];[exact(Done(Keep2(Keep1 Buf)))|apply(Yem l3 l2 ev(f_equal(@Yx _)F3))].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
assert(Buf3:Yad u3 ev)by exact(Keep3(Keep2(Keep1 Buf))).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(proj2(Ytd chg u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
pose proof(proj2(Ytd chg u3 u4 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yem last l3 ev(f_equal(@Yx _)Ft)).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCV ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(BufZ:YjK z ev rec).
{ assert(BufE:Yad en ev)by exact(Keep5 Buf4).
destruct ext.
- destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(_&Keep&_&_&_&_& (S&_) &_).
exact(conj S(Keep BufE)).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|apply(YjP en z ev)].
+exact(Yua en z _(proj1 M5)Body _(or_intror(or_intror(or_intror eq_refl)))).
+intros i I;unfold Yl;unfold Yn8 in I.
pose proof(YaK _ _ _ N)as((_&Gap&_) &_).
refine(Y7G input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In) (proj1(proj2(proj1(proj2(proj2 Ben)))))_ Kp Kaddr Spen _ _ U P Body _).
all:try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
+exact BufE. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(proj2(Ytd T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr BufZ Tail Lf)).
Qed.
End Qbdy.
Module Qbdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qbdy QbIR Qiq QbTV QbTN QT QV9 Qan QaF QbD Qah QtB QdJ QQ Qba Qbu Qbc QeU Qac Qai QJ QaU Qab QY QN QJ8 QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem Ygcc input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\ Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
split.
2:{ exact(YgDt input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(YgER main sys s t root stack ev rec tail l op bs tx msg fence first Byte At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YffQ input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[exact Jy|].
destruct Kind as[->|[->| ->]].
- exact(Ygcb input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
- exact(Ygcb input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
- exact(Ygcb input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
Qed.
End Qbdz.
Module Qbe0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qlu QbIQ Qbaz QT QU Qan Qaa QaE Qba Qbu Qai Qct QJ QaU QN QG Qaz Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem Ygcd input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ en ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya9 z ev rec/\Yfz en z bs tx msg fence first.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaK _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(YffO input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YgV8 input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After(proj1(proj1(proj1(proj2 B))))R Cache Idx Order Key Hi Fit Run).
Qed.
End Qbe0.
Module Qbe1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qlu Q7y QbWP QbIR QbNd QbTN Qbe0 QbWN QFa QT QV9 Qan Qvo QaF Qah QaE QtB QdJ QQ Qba Qbu Qbc QeU Qx7 Qac Qai QJ QaU QY QN QJ8 QG Qaz Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Lemma Ygce {F}(s x y:state 64 F)bs tx msg fence first:YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Yfz s x bs tx msg fence first ->Yfz s y bs tx msg fence first.
Proof.
intros[Eq|(_&D&B&K&_)]W H;[exact(YvD s x y _ _ _ _ _ Eq H)|].
refine(Yrd s x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp&_&_&_&P&A&Max&_).
refine(YuI x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yn;rewrite K by(apply in_or_app;left;cbn;tauto);exact P|exact A|exact(conj(N.le_refl _)Max)|apply K;apply in_or_app;left;cbn;tauto|apply K;apply in_or_app;left;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Ygcf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(proj1(proj2(Yfvr(fun y=>Yfz s y bs tx msg fence first) (fun x y=>Ygce s x y bs tx msg fence first)main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YffQ input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split.
2:{ split;[|exact(proj1 Ly)].
assert(Zero:Yfz s s bs tx msg fence first)by(intros owns R0;exists owns;auto).
refine(Yrd s h y _ _ _ _ _(YvD s s h _ _ _ _ _ Eq Zero)_).
destruct Kind as[->|[->| ->]].
- exact(YgMb input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)).
- exact(YgMb input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)).
- refine(YgMb input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Pre.
destruct(Ygcd input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After)as(Stz&W).
exact(conj Stz(Yrd h en z _ _ _ _ _ Pre W)). }
destruct Kind as[->|[->| ->]].
- exact(YgKn input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YgKn input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YgKn input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgKk input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qbe1.
Module Qbe2.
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
Import Qfa Qbf QbcH QZ QgH QdX Qb1 QwK QaF Qaa Qap Q4o Qam QaV QbDH Qadd Qx8 Qfp Qbo QQ Qbc Qfx QdT Qac Qay QJ QbK Qaj QN Qada Qao QfP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Y8K {F}(x:state 64 F)ev rec a v:=Y3b x ev rec/\memory x a=v.
Lemma Ygcg {F}(x y:state 64 F)ev rec a v:Yx y=Yx x ->Y8K x ev rec a v ->Y8K y ev rec a v.
Proof.
intros Eq(W&Old);split;[exact(YeG x y ev rec Eq W)|now rewrite(f_equal fst Eq:memory y=memory x)].
Qed.
Theorem Ygch {F} conditional(s t:state 64 F)ev rec a v r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->Y8K s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->Y8K t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>Y8K x ev rec a v).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ygcg x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yez(jump_body conditional)s P(jump_body conditional)).
{ refine(YdCJ(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W&Old);pose proof W as((Ev&_) &_).
assert(A:eval x(YfP(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdQ x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdCH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YMV _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
pose proof(YfK9 x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy&_).
assert(Fields:forall i,8<=i<=232 ->Yl y ev i=Yl x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|].
rewrite(YfLH x y _ _ _ res A Width E a Out);exact Old.
+intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct L as(W&Keep).
split;[exact(Y3a q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(eq_trans(YgXm q x y ev rec 2 res Old Mx Fr Gap W E Good a Cls)Keep).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(Ygcg x z ev rec a v Eq L).
+exact(Yqm(jump_body conditional)s P T YcN(YgXl(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
  Theorem Ygci {F} conditional(s t:state 64 F)ev rec a:eval s Yar=Some(ValWord(n2w(YHN conditional))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->Yfq ev rec a ->Y8K s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=Ya2 s(n2w(YHN conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Y8K z ev rec a(memory s a)).
{ intros z r Run Good;destruct(Ye24 conditional)as(Route&Look).
apply(YAT en z _ _ _(fun x=>Y8K x ev rec a(memory s a))r Route Look eq_refl M(fun x y=>Ygcg x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(Ygch conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);destruct o;exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w(YHN conditional))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
End Qbe2.
Module Qbe3.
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
Import Qfa Qbe2 QbcH QOs QAz QO8 Qgu QT QfQ QgH QdX QwK QaF Qap Qah QaV Qx8 Qbo QQ Qbc Qfx Qac Qay QDZ QJ QbK Qaj Qgz QN QbDI QG Qao Qvx QfP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Ygcj {F} stmt(s t:state 64 F)ev rec fuel r a v:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->Y8K s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaX r ->Y8K t ev rec a v.
Proof.
intros Check M Fr Gap Watch(Live&Old)Run Flow.
split;[exact(Y3a stmt s t ev rec fuel r Check M Fr(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Run Flow)|].
exact(eq_trans(YgXm stmt s t ev rec fuel r Check M Fr Gap Live Run Flow a Watch)Old).
Qed.
Lemma Ygck input ctxt s0 k ev rec a v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->Yez QG.entry_call start(fun x=>Y8K x ev rec a v)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>Y8K x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(Ygcg x y ev rec a v E)).
assert(Ord:forall p,Yeo(effect_function YcN 2)p=true ->Yez QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(Ygcj p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Old).
split;[exact(proj1(YfKF x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
- rewrite K by exact Sa;exact Old. }
apply YbNG;[exact Same| |].
- apply(YgXl _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbND.
+apply Ord;vm_compute;reflexivity.
+refine(YfL0 input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(Ygcj YdCP u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good||contradiction)).
Qed.
  Theorem Ygcl input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yez QG.entry_call start(fun x=>Y8K x ev rec a(memory s a))body ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yfq ev rec a ->Y8K s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=Ya2 s op).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Y8K z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>Y8K x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ygcg x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qbe3.
Module Qbe4.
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
Import Qfa Qbe3 Qbe2 QbcH Qgu QZ QT QdX QaF Qaa Qap QbD Qfp Qbo QQ QbDY Qmb QRJ Qbc Qfx QdT QbCw Qhq QfW Qaq QJ QbK QN QG Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition saved_slot(ev rec a:word 64):=w2n rec<=w2n a/\ w2n a+8<=w2n rec+104/\ exists i,i<=96/\ a=(rec+n2w i)%w.
Lemma YJ7 {F}(x:state 64 F)ev rec a v:saved_slot ev rec a ->Y8K x ev rec a v ->cellP x ev rec a v.
Proof.
intros(L&H&_)(W&Old);split;[exact W|split;[|exact Old]].
destruct(proj1(proj2 W))as(b&c&top&B&C&_&_&Side).
intros b' c' B' C';rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;lia.
Qed.
Lemma Ygcm {F} stmt(s:state 64 F)ev rec a v:mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Fr Gap Slot site f args Check Here x p ls rt o z Visit(Words&_&Old)Enter Run Good.
apply(YJ7 z ev rec a v Slot).
exact(YgXl stmt s ev rec a v M Fr Gap(or_introl(proj2(proj2 Slot)))site f args Check Here x p ls rt o z Visit(conj Words Old)Enter Run Good).
Qed.
Lemma Ygcn {F}stmt(s t:state 64 F)ev rec fuel r a v:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaX r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Slot(W&_&Old)Run Flow.
apply(YJ7 t ev rec a v Slot).
exact(Ygcj stmt s t ev rec fuel r a v Check M Fr Gap(or_introl(proj2(proj2 Slot))) (conj W Old)Run Flow).
Qed.
Lemma Ygco {F}(e y:state 64 F)ev rec a v o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad e ev ->YZ e ->cellP e ev rec a v ->evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaX o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(YfMC e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(Ygcm root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfMD x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfLZ x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_&Hi&_);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_&Hi&_);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+intros b0 c0 B0 C0;rewrite(YfME x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfME x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(Ygcn YfLc x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.
Theorem Ygcp {F}(s t:state 64 F)ev rec a:eval s Yar=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Yfq ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad s ev ->YZ s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct YfMP as(Route&Fn).
apply(YfMH s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(Ygco(set_locals FEMPTY(dec_clock(Ya2 s(n2w 81))))y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.
Lemma Ygcq {F}(start e y:state 64 F)(rev:bool)ev rec a v o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w -> (forall i,List.In i YT7 ->Ymy(w2n ev+i)8 a) ->Yad e ev ->YZ e ->cellP e ev rec a v ->evaluate(output_body rev,e)=(o,y) ->YaX o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(YfNq start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Ygcm _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(YfNl x z ev rec a v Fr Gap Out K Px).
Qed.
Theorem Ygcr input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w(YN4 rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Yfq ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i YT7 ->Ymy(w2n ev+i)8 a) ->Yad s ev ->YZ s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNr input ctxt s0 k s t ev rec(n2w(YN4 rev))(YfJG rev)(output_body rev)a D(output_nullary rev)(output_code rev)); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(Ygcq start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
End Qbe4.
Module Qbe5.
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
Import Qjr Qx1 Qfa QiD QbZB QbZD QbZC QM7 Qbe4 QbTN QHe Qas Qgu QT QU Qkq QoG QgH QdX QV9 Qan QaF Qaa Qc0 Qah QrX Qf8 QaV Qfp Qbo QtB QdJ QdE QQ QbF Qba Qbu Qbc Qfx QeU Qac Qai Qay QJ QaU Qec QgY Qab Qaj Qgz QY QN Qkc QJ8 QG Qao Qaz QfP Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem Ygcs(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b x val0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true ->Yeo(effect_function YcN 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true -> (ext=true ->Yaj bs tx) ->reached QG.entry_call start fb h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->saved_slot ev rec x ->YO2 ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgRp _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&_) &_)|(u1&l1&_&S1&M1&B1& (K1&_) &_&_&R1&F1)].
{ exact(YgRt h t ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l1 t ev rec x val0(f_equal(@Yx _)F1)).
pose proof(YgRt h u1 ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YgRr _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&_) &_&A2&_&R2&F2).
apply(cellP_data l2 l1 ev rec x val0(f_equal(@Yx _)F2)).
pose proof(YgRt u1 u2 ev rec x val0 Fr Unt G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YgRq _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&_) &_)|(u3&l3&c&S3&M3&B3& (K3&_) &_&Loc3&R3&F3)].
{ exact(YgRt u2 l2 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l3 l2 ev rec x val0(f_equal(@Yx _)F3)).
pose proof(YgRt u2 u3 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Ygcn chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(Ygcn chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(Yfeo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(YgEv u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(YOS u4 u5 ev rec x val0 Fr Gap Rx G4(proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(YffK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yj5 u5 en _ _ eq_refl Cache5)(Yek u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YOS en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yj5 u5 en _ _ eq_refl Cache5)(Yek u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Ygcn T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
- destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YOS en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(Y7G input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Ygcn T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
Qed.
Theorem Ygct input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->saved_slot ev rec addr ->Yfq ev rec addr ->YO2 ev addr ->w2n rec<=w2n addr ->cellP s ev rec addr(memory s addr) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct YzL as(Cc&Ka&Kc).
exact(Ygcs false input ctxt s0 k _ Yka YBD h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct YzL as(Cc&Ka&Kc).
exact(Ygcs false input ctxt s0 k _ Yka QiD.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(Ygcs true input ctxt s0 k _ YAy size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main sys en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main sys en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbe5.
Module Q7X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbV Qbdz Qlu Qbe1 QM7 QmB QbbE QbZ Qbe5 Qbc7 Qbe4 QbcC QE5 Qas Qb2 QZ QT QdX Qb1 Qan Qco QaF Qaa Qap QaG Qzs QaE QoL Qfp QtB Qbc Qai QJ QkM QY QN QG Qkh Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Y6o(s t:S)bs tx msg fence first:Yfz s t bs tx msg fence first ->Ycb s t bs tx msg fence first.
Proof.
intros Keep owns R;destruct(Keep owns R)as(more&T&Add).
exact(Yen t bs tx msg fence first more owns Add T).
Qed.
  Lemma YZp(s t:S)ev msg:Ybi s ev msg ->Ybi t ev msg -> (forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i) ->forall i,i=152 \/i=160 ->Yl t msg i=Yl s msg i.
Proof.
intros(A&B)(C&D)Keep i E.
rewrite !Ybx;destruct E as[->| ->]; [rewrite<-C,<-A;rewrite<- !Ybx;exact(Keep 168(or_introl eq_refl))|rewrite<-D,<-B;rewrite<- !Ybx;exact(Keep 176(or_intror eq_refl))].
Qed.
Lemma Ygcu(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> (i=168 \/i=176) ->let a:=(ev+n2w i)%w in Yna ev rec a/\Yfq ev rec a/\YO2 ev a/\ w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
Theorem Ygcv input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yqz bs tx msg fence first s ->Yqz bs tx msg fence first t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&_&_&_&_&_&_&Rows)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ygcc input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_&et&rt&atab&ktab&_&_&_&Stt&_&_&Links).
pose proof(proj1(proj1 Xt))as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgXR s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ Saved).
- apply Y6o.
exact(Ygcf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+exact(proj1(proj2(YgVW input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
+refine(YZp s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j Choice;destruct(Ygcu s ev rec j Fr Gap Live Choice)as(Cls&Hand&Unt&Rx&Cell).
exact(YgVy input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- intros i Choice;destruct(Yz5 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(Ygct input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a D Kind Root Site U P Time Floor Order N Lo J Ix L Slot Hand Unt ltac:(lia) (YJ7 s ev rec a _ Slot(conj Live eq_refl))Fetch Call).
Qed.
End Q7X.
