From Candidate Require Import ProofBatch0096 ProofBatch0092 ProofBatch0109 ProofBatch0054 ProofBatch0067 ProofBatch0080 ProofBatch0091 ProofBatch0002 ProofBatch0066 ProofBatch0081 ProofBatch0110 ProofBatch0108 ProofBatch0095 ProofBatch0097 ProofBatch0084 ProofBatch0082 ProofBatch0023 ProofBatch0018 ProofBatch0014 ProofBatch0040 ProofBatch0000 ProofBatch0032 ProofBatch0011 ProofBatch0004 ProofBatch0046 ProofBatch0055 ProofBatch0089 ProofBatch0006 ProofBatch0077 ProofBatch0047 ProofBatch0074 ProofBatch0044 ProofBatch0003 ProofBatch0057 ProofBatch0102 ProofBatch0090 ProofBatch0085 ProofBatch0036 ProofBatch0035 ProofBatch0007 ProofBatch0093 ProofBatch0086 ProofBatch0103 ProofBatch0034 ProofBatch0058 ProofBatch0012 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0013 ProofBatch0094 ProofBatch0073 ProofBatch0019 ProofBatch0063 ProofBatch0069 ProofBatch0083 ProofBatch0025 ProofBatch0021 ProofBatch0010 ProofBatch0053 ProofBatch0062 ProofBatch0056 ProofBatch0001 ProofBatch0043 ProofBatch0098 ProofBatch0070 ProofBatch0022 ProofBatch0100 ProofBatch0099 ProofBatch0076 ProofBatch0101 ProofBatch0065 ProofBatch0051 ProofBatch0049 ProofBatch0060 ProofBatch0059 ProofBatch0078 ProofBatch0064 ProofBatch0026 ProofBatch0087 ProofBatch0088 ProofBatch0107 ProofBatch0071 ProofBatch0075 ProofBatch0106 ProofBatch0020 ProofBatch0105 ProofBatch0029 ProofBatch0041 ProofBatch0038 ProofBatch0061 ProofBatch0068 ProofBatch0037 ProofBatch0042 ProofBatch0031 ProofBatch0009 ProofBatch0005 ProofBatch0052 ProofBatch0028 ProofBatch0050 ProofBatch0072 ProofBatch0104 ProofBatch0079.
From InitE.InitE Require Parameters SourceSemantics.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require HostMemory Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qc17.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbY0 QbR7 Qbz1 Qar QgA QrP QbQA QZ QbP QsJ QwG QoN Qc15 Qc16 Qbvb QbvZ Qc14 QkP Qbad Qok QWI QkN QbY Qc4 QaJ QfN QeN Qaq QQ QN Qkm QaF Qac Qet QaS Qad Qbm QaX.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>Y0i t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).


Definition YhPo(s t:S)ev(rec:word 64)tail:=
YeP s t bs tx msg fence first/\
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->
forall x,YB b len x ->memory t x=memory s x) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p).

Theorem launch_step(start s t:S)hp:
mapped s ->Yo s hp ->Yvh start s bs tx msg fence first ->
YTB(dec_clock s)t ->YhGT s t ->YSI start t ->
(forall ev,YF s ev ->~YF t ev ->forall c r,YF t c ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->Yct t c r/\YhGP t c r) ->
(forall ev rec tail,YaK s ev rec tail ->YhPo s t ev rec tail) ->
Yvh start t bs tx msg fence first/\
forall c r frames,YaK t c r frames ->Family t frames.
Proof.
intros M Hp((Bank&X) &Res) (pc&op&u&_&_&_&_&Site&Call&End) (Order&Hist)BankT Child Writes.
destruct Bank as(ev&rec&tail&root&stack&Live&N&Spill&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaK s ev rec tail)by exact(conj E(conj R Spill)).
destruct(X ev rec tail C)as((l&Inv) &Park).
destruct(Hist ev rec tail C)as(Meter&Place&Hot&Empty).
destruct(Writes ev rec tail C)as(Pass&Heap&Rows).
pose proof(proj1 Meter)as Obs.
assert(D:memaddrs t=memaddrs s).
{ change(memaddrs(Yl t)=memaddrs s);rewrite End;exact(proj1(evaluate_invariants _ _ _ _ Call)). }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t)).
{ intros low A;change(YaJ low(globals(Yl t)));rewrite End.
exact(YhPl(Qb4.Ybm(Ya5(dec_clock s))pc)u M Call low A). }
destruct(YhPm s t root stack ev rec tail l bs tx msg fence first hp D Mono N Hp Inv
(Res ev rec tail C)Pass Heap Park Obs Hot)as(Pack&Away&Held).
destruct(YhGQ start s t ev rec tail root stack bs tx msg fence first C N Meter BankT
Order Pack Away Held(proj1 Place) (fun Ne=>conj(Empty Ne)(Child ev E Ne)))as(Full&Shape).
split;[exact Full|].
pose proof(YhPn bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail root stack
N(proj1(proj2 Inv))Obs Hot Rows)as All.
intros c r frames Chain;destruct(Shape c r frames Chain)as[-> | ->];[|exact All].
intros p q I;exact(All p q(or_intror I)).
Qed.
End Family.
End Qc17.

Module QKx.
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
Import Qeb QaA QgG QbMU QbMV QvS QbMW Qb6 Qqp QbNC QbMY Qar QY QT QU Qno QrP QaC QQ Qa8 QsN Qac QiD QN Qas Qaz QKw QaQ Qad Qbt QaW Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import Qae Qaq QaR.

 
Definition YkX {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=
forall X,Y7 x bs tx msg fence first X ->
Y7 y bs tx msg fence first X/\
forall b len a,X b len ->sel b len ->w2n msg+176<=w2n b ->YB b len a ->memory y a=memory x a.

Lemma Yof {F}(x y:state 64 F)bs tx msg fence first sel:
Yl y=Yl x ->YkX x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya1 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.

Lemma Yib {F}(x y z:state 64 F)bs tx msg fence first sel:
YkX x y bs tx msg fence first sel ->
YkX y z bs tx msg fence first sel ->
YkX x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma YhPp {F}(x y:state 64 F)bs tx msg fence first sel:
Yb6 x y bs tx msg fence first ->
(forall a,w2n msg+176<=w2n a ->w2n a+8<=w2n Yz ->memory y a=memory x a) ->
YkX x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;lia.
Qed.
End QKx.

Module Qc18.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qbk0 Qc17 Q6d Qok QKx QbR7 Qbz1 QbNm Qx2 Qar QbQA QbY QaF Qkm.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>Y0i t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma YhPq(s t:S)start ev kb p:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YF s ev ->Frozen s s p ->
Ynb s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Frozen s t p.
Proof.
intros Layout Logs E Packet Step.
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Logs E)
as(ws&item&L0&Placed& (Gap0&Act) &Live&Cache).
destruct(YKR s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Packet)
as(items&Rows&Apart).
destruct(Yg1C s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L&Common&Sub).
assert(Gap:Ygtq s bs pl bo tx log msg fence L item).
{ split.
- intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg).
- intros parent A r I;exact(Act parent A r(proj1(Sub r I))). }
exact(YhM9 s t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(proj1(Step ws item L Placed Gap Common Cache))(fun r I=>Apart r(proj2(Sub r I)))).
Qed.

Definition YhPr(s:S)frames b len:=
exists p r:word 64,List.In(p,r)frames/\Yev s p b len.

Lemma YhPs(s t:S)start ev rec tail kb:
YfA start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YaK s ev rec tail ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
Ynb s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YkX s t bs tx msg fence first(YhPr s((ev,rec)::tail)) ->
YhPo bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail.
Proof.
intros((Bank&Reserve) &_&Tail)Chain Layout Logs Step Keep.
split.
- intros X R;exists X;exact(conj(proj1(Keep X R))(fun b len H=>H)).
- split.
+destruct(Reserve ev rec tail Chain)as(X&R&Own).
intros p r I b len Seg a Cell.
destruct(Own p r I b len Seg)as(H&Floor).
exact(proj2(Keep X R)b len a H(ex_intro _ p(ex_intro _ r(conj I Seg)))Floor Cell).
+intros p r I.
refine(YhPq s t start ev kb p Layout Logs(proj1 Chain)_ Step).
destruct I as[Eq|InTail].
*injection Eq as<- <-;exact(proj2(proj1 Logs)ev(proj1 Chain)).
*exact(Tail ev rec tail Chain p r InTail).
Qed.
End Family.
End Qc18.

Module Qc19.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qir QZ6 Qbk0 Qbk1 QKx QbMS Qar QT Qah QU QbEV QeZ QaJ Qf5 QaC QaU QbES QQ Qbm QaE Qcu Qcg QJ Qac Qag Qoy Qiu QmS QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YhPt(s u:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:=
Ynb s u bs pl rows n bo arr tx log buf address msg fence first lo kb/\
YkX s u bs tx msg fence first sel.

Lemma YhPu(s t u:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yl u=Yl t ->
YhPt s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
YhPt s u bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After E(Step&Held);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t u E Step).
- exact(Yib s t u _ _ _ _ _ _ Held(Yof t u _ _ _ _ _ _ E)).
Qed.
Lemma YhPv(s u:S)sel op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>YhPt s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaN YI YA s)as(j&W).
pose proof(YiO _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
destruct(Yhj s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZr _ s _ z op rv C Cen Hop DL Run)|exact(YfZY _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YhPu s t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZs _ s _ z op exn C Cen Hop DL Run)|exact(YfZZ _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(Ya0 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YhPu s t entry bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin Layout)
as(Live&Held).
destruct(YhZ t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Ytt entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YhPu s last u bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After End).
split.
2:{ refine(Yib s entry last _ _ _ _ _ sel Held _).
apply YhPp.
- intros X R;refine(YiS entry last _ _ _ _ _ _ R D B _ _).
+intros key I;apply Keys;exact I.
+intros a H;apply Words;lia.
- intros a _ H;apply Words;change(w2n Yz)with scratchStart in H;lia. }
intros ws item items Placed Sep Seed Prefix.
destruct(Live ws item items Placed Sep Seed Prefix)as(Rows&Cache).
split.
2:{ refine(YxQ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia. }
apply(Yfx1 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
End Qc19.

Module Qc1A.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Ast.

Import QGb Qc17 Qc19 Qc18 Q6d Qw3 Qok QKx Qbad QDI Qx2 Qar QT QaJ QaX Qb4 QbY Qf5 QaC QaU QQ Qcu QJ Qac.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem YhPw(start x y:S)kb ev rec tail:
mapped x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YaK x ev rec tail ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy x bs pl rows n bo arr tx log buf address msg fence first lo ->
YTB(dec_clock x)y ->
(forall pc(b:word 8)u,let en:=Ybm(Ya5(dec_clock x))pc in
reached YV(dec_clock x)YA en ->
eval en Yaq=Some(ValWord(w2w b)) ->
evaluate(YA,en)=(None,u) ->Yl y=Yl u ->
(w2n b=240 \/w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=245 \/w2n b=250) ->
YhPt en u bs pl rows n bo arr tx log buf address msg fence first lo kb
(YhPr x((ev,rec)::tail))) ->
YhPo bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail.
Proof.
intros M Before After Sep Chain Layout Logs(pc&b&u&Pc&Fetch&Price&Kind&Hit&Call&End)Rule.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
pose proof(Rule pc b u Hit Fetch Call End Kind)as Effect.
destruct(YhPu en u y bs pl rows n bo arr tx log buf address msg fence first lo kb
(YhPr x((ev,rec)::tail))Before After End Effect)as(Rows&Reservation).
refine(YhPs bs pl rows n bo arr tx log buf address msg fence first lo x y start ev rec tail kb
Sep Chain Layout Logs _ _).
- intros ws item L Placed Gap Seed Prefix.
apply(Rows ws item L(Yom x en ws bs eq_refl Placed)Gap
(YcN x en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After eq_refl Seed)
(YcK x en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix)).
- exact(Yib x en y _ _ _ _ _ _(Yof x en _ _ _ _ _ _ eq_refl)Reservation).
Qed.
End Family.
End Qc1A.

Module Qc1B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qc19 QKx QbmC QNC Qb6 QaC QmS QN QEo.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.

Import panLang.

Import HostMemory.

Lemma YhPx {F}(s t:state 64 F)bs tx msg fence first sel:
refund_path s t ->YkX s t bs tx msg fence first sel.
Proof.
intros Path;apply YhPp.
- induction Path as[x y(Gl&D&B&Low)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
+intros X R;refine(YiS x y _ _ _ _ _ _ R D B _ Low);intros;now rewrite Gl.
+destruct(Ys5 stmt x y ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros X R;refine(YiS x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;apply in_or_app;now right.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros X R;refine(YiS x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+exact(YeL x y z _ _ _ _ _ IH J).
- intros a _ H;apply(Ygyc s t Path);exact H.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhPy(s pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YhPt s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
refund_path pre t ->
YhPt s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After(Live&Held)Path;split.
- intros ws item L Placed Gap Seed Prefix.
destruct(Live ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(conj(YGQ pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows)
(YGP pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cache)).
- exact(Yib s pre t _ _ _ _ _ _ Held(YhPx pre t _ _ _ _ _ _ Path)).
Qed.
End Qc1B.

Module Qc1C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qc1B QTH Qc19 Qbb8 Q0S QQ6 QbxT QH6 QbXs QbXr Qx2 QbXy Qar QT Qfb Qb3 Qan Qap QaF QbM QDW Q0y QaC QbI QaU Q7S Qbq Qk3 QaN QQ QbT QjE Qa8 Qab Qai Qcu QoU QJ QaV Qac Qag Qk5 Qaa QN QG Qaz Qkl Qav Qa6.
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

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhPz sel input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yaj bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let W:=fun x=>YhPt s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
(forall pre rr,evaluate(YdK(Yh f0),h)=(rr,pre) ->YaW rr ->
Live ev rec(ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(YdK(Yh f0),h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f0)h Ybn en ->
Yl7 en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->W mid) ->
W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout W Write Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcD s ev rec St)as Lo.
pose proof(YhJk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdK(Yh f0),h)=(result,pre) ->YaW result ->
Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->YrI pre t ev ->
W t/\Ycj t).
{ intros pre((Watch&_) &_)L Tail.
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhPy s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaO _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfSm op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(YhPu s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgST en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YgSZ h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t/\Ycj t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfSn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(YX9 t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (YgSf h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc1C.

Module Qc1D.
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
Import QaA QcM QbkH Qc19 QfJ Qb6 Qx2 QEl Qar QrX QaC QkU Qme Qd5 Qmt Qbj QN Qaq Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhQ0(start origin x z:S)sel hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall ws item,YaC x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YhPt origin x bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
YhPt origin z bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (Step&Hold).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yc0 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ intros X R;destruct(Hold X R)as(Rx&Stay);split.
- refine(YZl x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ X Rx).
intros a A;apply Mem;[pose proof(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros b len a Own Pick Low Cell;rewrite<-(Stay b len a Own Pick Low Cell).
destruct Rx as(cursor&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yc0 x hp cursor P H)as Eq;subst cursor.
destruct(Fit b len Own)as(_&_&Bound);unfold YB in Cell;apply Mem;lia. }
intros w q list0 Place Sep0 Seed Initial.
destruct(Step w q list0 Place Sep0 Seed Initial)as(Old&Data).
destruct(live_cache_unique x ws item w q(proj1 Cache)(proj1 Data))as(-> & ->).
split.
2:{ pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yc0 x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yis x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YkU x hp ws item Base Ready b len R)as(_&_&End).
unfold YB in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtL x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
destruct Cache as(_&_&_&q&o&f&w&L&Sep).
pose proof(Yc0 x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(YqN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)]. }
clear Rows;rename Old into Rows.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YguW x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm list0
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;
try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);
destruct(YcA x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YB in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qc1D.

Module Qc1E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbXt QbXu QTC QbmF Qx2 Qo2 Qar QT Qh2 Qap QbM Qx6 QaC QaU QgF Qsz Qk3 QQ Qi7 Qao QJ QN QG Qam Qav Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QKx Q6e Qbp QwZ Qaq QU Qb3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhQ1 sel(x t:S)bs tx msg fence first:
fresh_step x t ->YkX x t bs tx msg fence first sel.
Proof.
intros(hp&stop&Frame&_)X R;split;[exact(Yti x t _ _ _ _ _ _ hp stop R Frame)|].
intros ptr len a I _ _ Cell.
destruct R as(q&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yo in H,P;rewrite P in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound);apply Keep;unfold YB in Cell;lia.
Qed.
Lemma YhQ2 sel(start x t:S)ev rec site args p ls rt r bs tx msg fence first:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->Yay x ev rec ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
YkX x t bs tx msg fence first sel.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
apply YhPp.
- intros X R;pose proof R as(hp&_&_&_&H&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yti x t bs tx msg fence first X hp hp R _).
constructor;[exact H|unfold Yo;rewrite(Keys _(or_introl eq_refl));exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply Low;change(w2n hp<=scratchStart)in Max;lia.
- intros a _ H;apply Low;exact H.
Qed.
End Qc1E.

Module Qc1F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qjl QaA Qar Q1X QU Qb3 Qan QQ QsN QnT Qai QJ Qaa QaI QaR QN QkE QG Qxe QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QKx QiD Qaq.
Theorem YhQ3 sel input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
YkX en z bs tx msg fence first sel.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yqu en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz&ROz&Fz).
split;[exact(Yd0 z bs tx msg fence first O owns(fun ptr len I=>or_introl I)ROz)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Fz;split;[unfold YB in Cell;lia|exists ptr,len;exact(conj(or_introl Part)Cell)].
Qed.
End Qc1F.

Module Qc1G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgG Qbg QaB QkP QT Q1X QU Qbf QbHL QdI Qbh QMt QaC Qr2 QQ QcI Qaw QwZ QR1 Qab QbD Qag Q5k Q0d QaI QaR QN Qaz QaQ Qad Qam QaW Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Import QD6 QKx QiD Qaq.
Theorem YhQ4 {F} sel(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YkX s t bs tx msg fence first sel.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YR3 s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgJ entry z bs tx msg fence first O
(Yg7 en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf5d u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(Yg7 z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(Yd0 t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YR3 mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part _ High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold YB in Cell;lia.
Qed.
End Qc1G.

Module Qc1H.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QkP QbVy QD6 Qar QT QU Qb3 QbHM QbHN Qan Qaj QaC QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qc1F Qc1G QKx QbXj QOs QO4.
Lemma Y3r {F}(x y z:state 64 F)bs tx msg fence first sel:
Yl z=Yl y ->YkX x y bs tx msg fence first sel ->
YkX x z bs tx msg fence first sel.
Proof. intros E R;exact(Yib x y z _ _ _ _ _ _ R(Yof y z _ _ _ _ _ _ E)). Qed.
Theorem YhQ5 sel input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YkX ex ef bs tx msg fence first sel.
Proof.
intros D start Sys Visit U P Time Sponge Gap After RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }


destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQ3 sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(Yib ex en z _ _ _ _ _ sel(Yof ex en _ _ _ _ _ _ eq_refl)CacheZ)as PostZ.
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Y3r ex last1 ef bs tx msg fence first sel Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YhQ4 sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
pose proof(Yib ex en2 z2 _ _ _ _ _ sel(Y3r ex z en2 _ _ _ _ _ sel eq_refl PostZ)Keep)as Cache2.
apply(Y3r ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Y3r ex u2 last2 bs tx msg fence first sel Final(Y3r ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End Qc1H.

Module Qc1I.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QaB QkP Ql7 QGb QbXt QbY5 QDI QbN3 QbN1 Qar QY QT Q1X Qpa QU QDr Qfb QcA Qap QaC QQ QgD QR1 Qbn Qac QwC Qbz Qadj Qbo QzR QaR QN Qas Qnw QaQ Qc0 QhR Qad Qcp Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.

Import ListNotations.

Import QKx QiD.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhQ6 sel(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:
YH ev ->mapped s ->
YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YwZ s(Yaa(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
YkX s t bs tx msg fence first sel.
Proof.
intros Fr M Setup RelKey Addr Run owns Rt.
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yj s ev 168=Word(Yx r))by(rewrite Pa;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx r))by(rewrite Pa,A;apply Ybp).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(YhG s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YfyK en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men
(Yg7 s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)
as(Post&Keep&_).
split.
- exact(Yd0 t bs tx msg fence first O owns(fun b len I=>or_introl I)
(Yg7 fin t bs tx msg fence first O Ft Post)).
- intros b0 len a Part _ _ Cell;rewrite(f_equal memory Ft:memory t=memory fin).
exact(Keep b0 len a(or_introl Part)Cell).
Qed.
End Qc1I.

Module Qc1J.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0S QH6 Q4o Qbm7 Qx2 QbVi Qar QT Qkd Qb3 Qan Qaj QaC Qyr QQ Qa8 Qfv Qab Qai Qao QJ QaV Qk5 Qaa QN QG Qaz Qam Qsz.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qc1H Qc1I QKx QTC Qav Qk3 Qap QaU.
Lemma YhQ7 sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n rec+104<=w2n ev ->Yay x ev rec ->
Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(YdK(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->YkX x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(Yib x en z _ _ _ _ _ sel(Yof x en _ _ _ _ _ _ eq_refl)
(YhQ5 sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.

Lemma YhQ8 sel(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:
mapped x ->YH ev ->Y8 x ->Yay x ev rec ->
YjM x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YE1(set_locals ls(dec_clock x))ev ->YkX x z bs tx msg fence first sel.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18 en z ex(proj1 M)Body). }
pose proof(YJB bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
exact(Yib x en z _ _ _ _ _ sel(Yof x en _ _ _ _ _ _ eq_refl)
(YhQ6 sel en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body)).
Qed.
End Qc1J.

Module Qc1K.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qbvm QbXv Qbb8 QbVz Q0S QbbS QQ6 Q7U QbcK Q6e Qbcp QH6 Q4o QbmC QNC QbXt QbXu QTC QSF Qbvq Qx2 QbVi QbY7 Qar QY QT Qkd QYd QEs Qb3 Qap QbU QbM QaC QgF Qbq QpW QdH Qk3 QQ Qe8 Qfv Qab Qao QJ Qac Qag Qk5 QN QG QAh Qam QEw QbRI Qav Qa6 QKx Qc1B Qc1E Qc1J Qc1H.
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
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhQ9 sel start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdK(Yh f0),h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgTU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Ygdd bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>YkX s x bs tx msg fence first sel in
(forall site args x p ls rt v z,
Yay x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(YdK(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Yln s x ev msg).
assert(Shift:forall x z,Yo2 x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Yib s x z _ _ _ _ _ sel Lx(YhPx x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ykx s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((Ykx s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgI Yg6 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yib s x z _ _ _ _ _ sel Lx0(YhQ2 sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(Yqf s x z rec Rx(Y3D start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YWF start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3t _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yp8 s x z ev msg Saved(conj Low High))).
- exact(proj2(YFm start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymc in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YN q(strlit "ext_code_of")args' ->reached(YdK(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YEO bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdf s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YE1(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yh5 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgT6 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgJ opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgSa opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y34 s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTC x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(Yib s x z _ _ _ _ _ sel Lx0(YhQ8 sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key)). }
2:{ exact(Yqf s x z rec Rx(YQX x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yp8 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdK(Yh f0))h YiM en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y1A en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(Yib s u y _ _ _ _ _ sel Su(YhPx u y _ _ _ _ _ sel(refund_memory u y _))).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgZz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(Yib s u y _ _ _ _ _ sel Su(YhQ1 sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqf s u y rec Ru(YQX u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiM en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqf s x y rec Rx Kp)(Pass(Y3r s x en _ _ _ _ _ sel eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqf s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yof s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc1K.

Module Qc1L.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0S QQ6 Qbcp QbxS Qbvn QH6 Qx2 Qar QT Qb3 Qan Qap QbM Qaj QaC Qbq Qk3 QQ Qa8 Qai QJ Qac Qk5 Qaa QN QG Qaz Qav Qc1K Qc1J QKx Q4o.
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

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhQA sel input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yaj bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(YdK(Yh f0),h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
YkX s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YNF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygde s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
enough(A:Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\YkX s pre bs tx msg fence first sel)by exact(proj2(proj2 A)).
refine(YhQ9 s bs pl rows n bo arr tx log buf address msg fence first lo
sel start h pre f0 r ev rec Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing _ Seed).
intros site args x p ls rt v z StX Handles Here At Enter Run Key. split.
- exact(Yga2 input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap StX Handles Here At Enter Run Key).
- intros R;exact(Yib s x z _ _ _ _ _ sel R
(YhQ7 sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap StX Handles Here At Enter Run Key)).
Qed.
End Loss.
End Qc1L.

Module Qc1M.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qbd2 Qbco Qb7z QTH Qc19 Qbm9 QbSx QfJ QbcP Q5h QKx QbYB QbcR QbmB Qc1C Q8t QbY1 QTC Qbdv Qx2 Qbcz Qc1D QbmL Qar QY QT Qb3 Qan QaJ Qbh QbY QaF Qf5 QwN QaC Qpd Qbq QQ QaL Qbm Qab QjZ Qai QJ QaV Qac Qk5 Qaa QN QG Qaz Qad Qae Qc1L.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhQB sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
YhPt s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)
Layout SP(stop&Hstop&Al&Lim).
destruct(YgyY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhPv s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhPz s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_ _).
{ intros pre rr Prefix Fl((_& ((Data&_) &_)) &_).
split;[|exact(YhQA s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h pre(Yaz op)rr ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Prefix Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)))].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value&Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcS input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgcP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgTO s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgT8 s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Y8j s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yer pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YoD en ev rec).
{ unfold YoD,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygdc en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yip pre en ev rec _(eq_sym(f_equal fst Data))
(Y6s s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgeF en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygyb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Yggd en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(YhQ0 start s pre mid sel top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygyu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End Qc1M.

Module Qc1N.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qbdj Qbdl QTH Qbb8 Q7r Q0S Qc0V QQ6 Qef QH6 QbmC QbXs Qx2 QbVi QbXy Qar QxQ QT Qfb Qb3 Qan Qap Qbr QaF Qf5 QbM Q0y QaC QaU Qbq Qk3 QaN QQ Qa8 Qai Qcu QJ QaV Qac Qag Qaa QN QG Qaz Qkl Qav Qa6.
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

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhQC input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yaj bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->YcB bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre u en mid val,
evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbX target u(Yh f0)h) ->
Yy pre=Yy u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybn en ->YF en ev ->Yy en=Yy u ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YEh u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->
Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcD s ev rec St)as Lo.
pose proof(YNF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbX(Yh f0),h)=(result,pre) ->YaW result ->
Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhOw s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->YrI pre t ev ->
Layout t/\Ycj t).
{ intros pre((Watch&_) &_)L Tail.
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YX7 start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygft h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP L(YX9 t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(YrI pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Yv4 input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaO _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygg8 f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(Yjb start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End Qc1N.

Module Qc1O.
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
Import Qb6 QnT QiD Qjl QaA QbJ QaB Q9L QbbX Qblj Qcw QT QU Qbib Qau Qan Qaj QlK QOd QQ QbT QsN Qc5 QVn Qab Qai QbL QJ Qcd Qgr Qac Qfd QgB Qnx Qaa QMI QaI QaR QMy QN Qqd QG Qad Qxe QKx Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Theorem YhQD sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,((account_key_phase true s tx key/\YeS s bs key) \/
(Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key)) ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\YkX s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Keys Ka RM.
enough(Out:forall X,Y7 s bs tx msg fence first X ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first X/\
forall ptr len a,X ptr len ->w2n msg+176<=w2n ptr ->YB ptr len a ->memory t a=memory s a).
{ split;[exact(proj1(Out _ RM))|].
intros X RX;destruct(Out X RX)as(_&R&K);split;[exact R|intros ptr len a I _;exact(K ptr len a I)]. }
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X RM RX)as Tables.

assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5w en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
enough(R:Yam t bs pl rows n bo arr tx log builder msg fence first/\Y7 t bs tx msg fence first O/\frozen O bs s t).
{ destruct R as(Post&Own&Keep);split;[exact Post|].
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part High Cell;pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YB in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)]. }
destruct Keys as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
Qed.
End Qc1O.

Module Qc1P.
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
Import Qjl QaA QbJ QaB Q9L QbbX Qblj Qcw QT QU Qbib Qau Qan Qaj QlK QOd QQ QbT QsN Qc5 QVn Qab Qai QbL QJ Qcd Qgr Qac Qfd QgB Qnx Qaa QMI QaI QaR QMy QN Qqd QG Qad Qxe Qc1O QKx Qc1H QwZ Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqn Ygf panLang.Skip).
Theorem YhQE sel input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->Ya9 start ws ->w2n YG<=w2n bs ->
Ye2 s tx 8 20 key ->Ye2 s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YkX s t bs tx msg fence first sel.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(Ycl a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last/\YkX en last bs tx msg fence first sel).
{ intros en last v At E Ad GE Get.
pose proof(YnC s en tx 8 20 key E Phase)as Tx.
pose proof(YnC s en bs 72 20 key E Block)as Bs.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YhQD sel input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge key(or_intror(conj Tx Bs)) (Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YvS in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid/\YkX(set_locals ls(dec_clock s))mid bs tx msg fence first sel).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm&Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
refine(Y3r s u t _ _ _ _ _ sel(eq_trans Frame(YjD _ _ _ _ End))_).
refine(Yib s mid u _ _ _ _ _ sel
(Yib s _ mid _ _ _ _ _ sel(Yof s(set_locals ls(dec_clock s))_ _ _ _ _ sel eq_refl)Kept)_).
refine(Yib mid b u _ _ _ _ _ sel(Yof mid b _ _ _ _ _ sel eq_refl)_).
destruct(Yqd _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|apply Yof;reflexivity].
assert(At:reached(Yh guestFn_get_account)s Ygf b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqn Ygf panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp&os&fs&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrb start b u hp Map(Yae _ _ _ D)
Site Ptr A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
intros X R;split;[exact(Yti b u _ _ _ _ _ _ hp next R Alloc)|].
intros ptr len q I _ _ Cell.
destruct R as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
apply Keep;unfold YB in Cell;lia.
Qed.
End Qc1P.

Module Qc1Q.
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
Import Qjl QaA Qbg QjA Q9L Qbk0 QbXh QB2 QbhH Qef Qb6 Qblj Qx2 QbmN Qiz Qcw Qar QT QU Qan QZ Qaj QaC QgL QlK QOd QQ QbT Qa8 QbP QsN QnT QVn Qab Qai Qao QJ QaV Qcd Qac Qaa QMI QaI QaR QMy QN Qaq Qa2 QG Qad Qxe Qae Qc1O QKx Qc1B QbmC QNC Qc1H.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhQF sel ws input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>Ynb o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ya9 start ws ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YkX en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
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
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof(proj2(YhQD sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y3r en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(Yib en y last _ _ _ _ _ sel(Yib en x y _ _ _ _ _ sel(Yof en x _ _ _ _ _ sel eq_refl)Keep) (YhPx y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qc1Q.

Module Qc1R.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s QCx QbcD QbcI QHK Q0S QbbS QQ6 QbfC QbfO Qef QH6 Qbbo QPx QTC Qx2 Qar QxQ QY QT QU Qkd Qan QZ Qap Qbr QaF Qf5 Qaj QaC QgL QgF Qk3 QQ Qa8 QR1 Qab Qai Qao QJ Qac Qaa QN QG Qam Qav Qae QbfP Qblo Qhh QbmO Qw3 QfJ Qblj Qjg QaV Qm5 QEl Qjl QbNA Qcd Qc1F Qc1P Qc1Q QKx.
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


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YhQG sel input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->
Y8 s ->YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YjZ bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YN site f args ->reached(before_mark YbX(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
YkX x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 s ws bs item(proj1 Cx)Placed)as(Low&End).
refine(Yib x(set_locals ls(dec_clock x))z _ _ _ _ _ sel
(Yof x(set_locals ls(dec_clock x))_ _ _ _ _ sel eq_refl)_).
destruct Names as[->| ->].
- destruct(Ygjx bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YZq s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI YbX _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.

pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd5 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhQ3 sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yg7 x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Yk3 en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhQE sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YV1 op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI YbX _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

destruct Le as((_&_& (Ix&_) &_) &_).
exact(YhQF sel ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qc1R.

Module Qc1S.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qbvm Qxg Qbvu Qbb8 Qbvv QbVz QbbS Q0T QQ6 Q7U QbcK Q6e QbfP Qef QbmC QNC QbXt QbXu QTC QSF Qbvq QxQ QY QYd QEs Qap QbU Qbr QaF Qf5 QbM QgF Qbq QpW QdH Qk3 Qe8 Qac Qag QAh QbRI Qav Qa6 QKx Qc1B Qc1E Qc1J Qc1H Qc1R QbcS Q0S QH6 Q4o Qbm7 Qx2 QbVi Qar QT Qkd Qb3 Qan Qaj QaC Qyr QQ Qa8 Qfv Qab Qai Qao QJ QaV Qk5 Qaa QN QG Qaz Qam Qsz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YhQH sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n rec+104<=w2n ev ->Yay x ev rec ->
Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(before_mark YbX(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->YkX x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI YbX _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(Yib x en z _ _ _ _ _ sel(Yof x en _ _ _ _ _ _ eq_refl)
(YhQ5 sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhQI sel input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbX(Yh f0),h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgTU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->YcB bs tx msg fence first s ev ->
Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\
YkX s pre bs tx msg fence first sel.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgcU s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.

set(LayoutAt:=fun x=>YkX s x bs tx msg fence first sel).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygjz s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Yln s x ev msg).
assert(Shift:forall x z,Yo2 x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Yib s x z _ _ _ _ _ sel Lx(YhPx x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ykx s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgZT s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykx s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yib s x z _ _ _ _ _ sel Lx0(YhQ2 sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(Yqf s x z rec Rx(Y3D start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YWF start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3t _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yp8 s x z ev msg Saved(conj Low High))).
- exact(proj2(YFm start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymc in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YN q(strlit "ext_code_of")args' ->reached(before_mark YbX(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YEO bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
split.
+exact(proj1(YgcV input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+intros Ry;exact(Yib s y z' _ _ _ _ _ sel Ry
(YhQH sel buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key)). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yqf s x z rec Rx W)|].
exact(Yib s x z _ _ _ _ _ sel Lx0(YhQG s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YE1(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTG op h x site args Op Mh Visit Here _).
destruct(wmark(YgJ op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgTF op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y34 s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTC x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(Yib s x z _ _ _ _ _ sel Lx0(YhQ8 sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key)). }
2:{ exact(Yqf s x z rec Rx(YQX x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yp8 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark YbX(Yh f0))h YiM en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y1A en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(Yib s u y _ _ _ _ _ sel Su(YhPx u y _ _ _ _ _ sel(refund_memory u y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgZz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(Yib s u y _ _ _ _ _ sel Su(YhQ1 sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqf s u y rec Ru(YQX u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiM en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqf s x y rec Rx Kp)(Pass(Y3r s x en _ _ _ _ _ sel eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqf s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yof s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc1S.

Module Qc1T.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qbdj Qbdl QTH Qbb8 Q7r Q0S Qc0V QQ6 Qef QH6 QbmC QbXs Qx2 QbVi QbXy Qar QxQ QT Qfb Qb3 Qan Qap Qbr QaF Qf5 QbM Q0y QaC QaU Qbq Qk3 QaN QQ Qa8 Qai Qcu QJ QaV Qac Qag Qaa QN QG Qaz Qkl Qav Qa6 Qc1B Qc19 Qc1S.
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

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhQJ sel input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yaj bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->YcB bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let W:=fun x=>YhPt s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
(forall pre u en mid val,
evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbX target u(Yh f0)h) ->
Yy pre=Yy u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybn en ->YF en ev ->Yy en=Yy u ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YEh u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->
W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout W Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcD s ev rec St)as Lo.
pose proof(YNF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbX(Yh f0),h)=(result,pre) ->YaW result ->
Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhOw s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark YbX(Yh f0),h)=(result,pre) ->YaW result ->W pre).
{ intros pre result Run Fl.
destruct(YhQI s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target)
as(((_& ((Data&_) &_)) &_) &_&Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->YrI pre t ev ->
W t/\Ycj t).
{ intros pre((Watch&_) &_)L Tail.
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhPy s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygft h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(YX9 t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(YrI pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Yv4 input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaO _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygg8 f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(YhPu s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End Qc1T.

Module Qc1U.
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



Import QbVu QPp QeE QY Qu4 Qa9 Qm5 QoA QmS Qkl Qad QaW Qbe7 Qbe8 Qb6 Qai Qac Qbh QbWR QbWT Qa3 QwZ Qy0 Qbp QZ Qe8 QbeC QbeD QRx QgI Qcv Qcs Qau QfQ Qc8 Qvp Qae QFa QbmR QI0 QbeB Qblj Qar Qe2 QT Qah Qci QcR Qjt Qap QjU QaF Qaj QaU QQ Qab QdW Qj4 QwJ QdG Q48 Qaf Qao QJ Qbw Qag QX7 Qaa QN QdF QG QkT QxJ Qbk0 Qbk1 QaC QCe Qbe9 QbeE Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation Both:=(fun x:S=>Ready x/\YrJ pre x bs tx msg fence first).
Lemma YhQK(x y:S)hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R&K)H;split;[exact(Ygh2 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
exact(Yp2 pre x y _ _ _ _ _ K(Yxt x y _ _ _ _ _ hp stop H)).
Qed.
Lemma YhQL input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->YF x child ->scratchStart<=w2n floor ->YgM x child floor ->
Both x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhQK x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YYS input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma YhQM input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
sourceBase<=w2n bs ->
forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(YghB pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post)X RX)|].
intros ptr len Part High q Cell.
destruct(proj2 Init X RX)as(Rx&Saved).
transitivity(memory x q);[|exact(Saved ptr len Part High q Cell)].
destruct Rx as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len Part)as(_&_&Bound).
exact(YghA input ctxt s0 k p en child bs hp q r y D Root Visit A Fr Bs Ptr Lim
ltac:(unfold YB in Cell;lia)ltac:(unfold YB in Cell;lia)Run Flow).
Qed.
Lemma YhQN(x y:S):
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygh7 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(Yp2 pre x y _ _ _ _ _ Old(YgRK x y _ _ _ _ _ E D B)).
Qed.
Lemma YhQO input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->scratchStart<=w2n floor ->YgM p child floor ->
(forall w,w2n floor<w2n w ->Ywz p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t) ->
(forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygh6 as Check.
refine(Yup prologue p Both YhQN YGb _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3g f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgM x child floor).
{ apply(Ytv p x child floor Fr Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcF x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(YhQL input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M
(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(YhQN x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
End Prologue.
End Qc1U.

Module Qc1V.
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
Import QFa QI0 QbeA Qblj Qar QT Qah QeZ Qd3 Qf4 Qce QZ QbF Qap QaF QbI QaU QQ QdG QJ Qac QN QdF QbAB QlL Qxi Qgy Qae QCe Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation Both:=(fun x:S=>Ready x/\YrJ pre x bs tx msg fence first).
Lemma YhQP(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YOD pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(Yp2 pre x y _ _ _ _ _ W(YvF x y _ _ _ _ _ E)).
Qed.
Lemma YhQQ(x y:S)ev rec:
Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdA8 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeC ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ygh4 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post)X RX)|].
intros ptr len Part High a Cell.
destruct(Old X RX)as(Rx&Saved).
transitivity(memory x a);[|exact(Saved ptr len Part High a Cell)].
destruct Rx as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len Part)as(_&_&Roof).
assert(Bound:w2n a+8<=w2n hp)by(unfold YB in Cell;lia).
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YhQR(s t:S)ev rec ret:
mapped s ->Ybh s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Both z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YS2 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YhQP z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YhQP u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YhQQ st u ev rec(YhQP z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YhQP last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJD _ _ _ _ R Tail)as(G&W).
refine(YhQQ before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qc1V.

Module QQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QEh QeC QFa Qhh Qbf1 QPG Qb6 QKq QgZ QeE QY QT Qah Qau QcR QZ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qaa QN Qaq QdF QG Qaz Qby QaW QnT QbhN QCe.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem YhQS input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YrJ en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcF s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb6 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Ycb en block tx anchor fence first key ->
YcL block key \/Ycb m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yb9 en m _ _ _ _ _ _ Preserve K)]. }
destruct(YgpN input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient(Lift _ SR)
(Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Keep).
exact(Yp2 en m t _ _ _ _ _(proj2 Pre)(proj2 Keep)).
Qed.
End QQ0.

Module Qc1W.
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
Import QFa QPq QB2 QPp QbeE QI0 QbeB QbeA QM1 QbfN QbfM Qb6 Qar QY QT Qjt QZ Qap Qbh QaF Qaj QbI QaU QQ Qab Qai QdG Qao QJ QaV Qac Qag QoA Qaa QN QdF QG Qkl QQ0 QCe Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YhQT input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybn en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YX4 pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
YrJ pre p bs tx msg fence first/\
forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YrJ pre t bs tx msg fence first.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Ygk5 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
assert(Init:YrJ pre p bs tx msg fence first).
{ intros X RX;split;[exact(proj1(proj2 Seed)X RX)|].
intros b len I _ q Cell.
destruct RX as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len I)as(_&_&Bound).
rewrite(f_equal memory E:memory p=memory entry),Low,(f_equal fst Data:memory en=memory pre);[reflexivity|].
change(w2n hp<=scratchStart)in Lim;unfold YB in Cell;lia. }
split;[exact Init|].
destruct Seed as(Tp&R&K&Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(Yp2 pre p t _ _ _ _ _ Init _).
exact(YhQS input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgK entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qc1W.

Module Qc1X.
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
Import QFa QPq QB2 QPp QbeE QI0 QbeB QbeA QM1 QbfN QbfM Qb6 Qar QY QT Qjt QZ Qap Qbh QaF Qaj QbI QaU QQ Qab Qai QdG Qao QJ QaV Qac Qag QoA Qaa QN QdF QG Qkl QbfT Qc1U Qc1V Qc1W QCe QKx QNP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YhQU(s t:S):Prop:=
exists entry final child cr msg out,
reached Ybn s(Yh guestFn_frame_start)entry/\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final/\
YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yj entry child 112=panSem.Word msg/\Yyq entry child cr msg/\
transfer_arguments s entry msg/\
(forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YhQV sel input ctxt s0 k lower(en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YX4 pre en bs tx msg fence first ->YhQU en t ->
memaddrs t=memaddrs en ->be t=be en ->YkX pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&
Ptr&Mode&Args&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
enough(Out:Ready t/\YrJ pre t bs tx msg fence first).
{ intros X RX;destruct(proj2 Out X RX)as(Rt&F);split;[exact Rt|intros ptr len q I _ High C;exact(F ptr len I High q C)]. }
apply(YhQN pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(YhQR pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(Ygk7 pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
destruct(YhQT pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Rp&Rel).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(YhQO pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Rp)Body Flow TimeP _
(YhQM pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YZM input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
exact(conj(Move site x args body ls rt Seen Here Enter v y Call Good)
(Rel site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
Lemma YhQW sel input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YX4 pre en bs tx msg fence first ->YgzP en t rec ->
memaddrs t=memaddrs en ->be t=be en ->YkX pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&
_&_&Ptr&Mode&Args&Keys&Older&_)Dt Bt.
refine(YhQV sel input ctxt s0 k lower en t D U P Root Data Dom Byte Time Low T J Rows _ Dt Bt).
exists entry,final,child,cr,cm,out.
exact(conj At(conj Run(conj End(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Mode(conj Args(conj Keys Older)))))))))))).
Qed.
End Prologue.
End Qc1X.

Module Qc1Y.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qjg Qbd2 Qo3 Qby2 QbNV QhF Qb7z QTH Qby3 Q5h Qhl QbdC Qw3 QbdA Q0S QbbS Qc1N QQ6 Qbd9 QbfC QbfK Q8t Qbmj QbfO QbY1 QbNA Qbcz Qtz QEl Qb3 QrP QaJ QbY Qf5 QwN Qpd Qbq Qk3 QaL Qbm Qaz Qav Q6d Qbmi QbSx Qbm9 Qir QcM QFa QfJ QbmQ QbmS QI0 QbmT QbmU QbfT QM1 QbfN Qbmb QbfM Qblj Qbld QY QT Qah Qjt Qan QZ Qbh QaF Qaj QbI QQ Qab Qai QJ QaV Qcd Qac Qag Qaa QN QdF QG Qkl QNP Qbmd Qbme Qbmg Qbmh Qbmc Qx2 Qbk0 Qbk1 Qar QaC Qad Qae Qc1T Qc19 QKx Qc1X.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YhQX sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YG<=w2n pl ->
YhPt s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)
Layout Good SP.
destruct(YgyY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhPv s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
YjM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjZ bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhQJ s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact E).
assert(Flow:YaW(@None(result 64)))by exact Logic.I.
pose proof(YNF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgeZ s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygjy s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgeW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgeU s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(Yga1 s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTW s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Y8j s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ AtEn))as Clock.
assert(Aen:Y8 en).
{ refine(Yv4 input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yy en=Yy pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yer pre en ev rec Same Stack)as St.
pose proof(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6s s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y3R pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(YZq s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YzY en).
{ refine(Y2X _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YX3 h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygju pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YXM h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(YgzR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(Yk2 pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(YqH pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
split.
- exact(YgzY pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout(proj1 Held)Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt).
- exact(Yib s pre mid _ _ _ _ _ sel(proj2 Held)
(YhQW pre bs pl rows n bo arr tx log builder msg fence first sel input ctxt s0 k lower en mid rec
D U P(Yn _ _ _ _ _ _ Root AtEn)Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)).
Qed.
End Qc1Y.

Module Qc1Z.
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
Import QCx QbkH QbcU QRD Qw3 QbVz Q0S QQ6 QbcB Qbc7 QH6 QTC Qx2 Qar QrX Qan Qap QbM QaC QQ QN Qav Qae Qbbn QKx Qaq Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).

Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Variable sel:word 64->N->Prop.
Local Abbreviation Has:=(fun x=>YkX s x bs tx msg fence first sel).

Theorem YhQY h early second:
mapped h ->Ygca s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
Y3u(creation_cut early second)h(fun x=>
((Ykx s x bs tx msg fence first ev rec watch/\
Has x/\Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\
YjZ bs pl rows n bo arr tx log buf msg fence first x/\Yln s x ev msg) /\
Yad x ev/\Y8 x) /\record_words s x rec).
Proof.
intros M Steps;apply(Ygbo _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Ygbd early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yc0 x hp q H Q)as ->;exact Bound. }
destruct(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
refine(Yib s x z _ _ _ _ _ sel Lx _).
pose proof(proj1(Ygau s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out(proj1 I)))as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yc0 x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YB in Cell;lia.
Qed.
End Prefix.
End Qc1Z.

Module Qc1a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QCx QJj Qhh QHK Q0S QbbS QQ6 QbfD QbfC Qef Qblo Qblj QbXt QTC Qx2 Qar QY QT QU Qkd Qan Qap Qaj QaC QgL QXU QQ Qa8 QR1 Qab Qai Qao QJ QaV Qcd Qac Qaa QN QG Qam Qc1F Qc1P QKx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhQZ sel ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjZ bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ya9 start ws ->YkX x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgjJ h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YZq s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI Yjh _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(Yib x en z _ _ _ _ _ sel(Yof x en _ _ _ _ _ sel eq_refl)_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd5 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhQ3 sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yg7 x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Yk3 en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhQE sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qc1a.

Module Qc1b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcV QCx Qbcb Qbml Qbca QJj QbwC Qbdd QbcU QfJ Qw3 QbVz Q0S QQ6 Qbc7 QbfD Qef QH6 Q4o QbmC QNC QbXt QbXu QTC QSF Qbvq Qx2 QbVi QEl Qar QY QT Qah Qkd Qau Qd3 Qb3 Qan QaJ Qap QbM Qaj QaC QgF QbEJ Qcb QXU Qbq QpW QdH Qk3 QQ Qa8 Qe8 Qab Qai Qao QJ Qac Qag Qaa Qj2 QN QG Qav Qc1Z Qc1a Qc1B Qc1E QKx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhQa sel input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys YA d ->
reached YA d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Yl h=Yl s ->
evaluate(Qbc7.creation_cut early second,h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yex ev rec watch ->YeC ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->YcB bs tx msg fence first s ev ->
Live ev rec watch pre/\record_words s pre rec/\
YkX s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:Ygca s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygce s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ygd3 Ygd5).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yak _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yak _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb4;rewrite A,B;exact Scratch.
}
pose proof(YhQY s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout sel h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>YkX s x bs tx msg fence first sel).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Yln s x ev msg).
assert(Shift:forall x z,Yo2 x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Yib s x z _ _ _ _ _ sel Lx(YhPx x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ykx s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ygbe s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yof s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykx s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgI YLl _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfj s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgjK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).

apply Join;[exact Lz|exact(Yqf s x z rec Rx W)|].
pose proof Layout as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yk2 s ws bs item(proj1 Cx)Placed)as(Low&End).
exact(Yib s x z _ _ _ _ _ sel Lx0
(YhQZ s bs pl rows n bo arr tx log buf address msg fence first lo sel ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)). }
subst f.
{ destruct(YgI Yjh _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yib s x z _ _ _ _ _ sel Lx0(YhQ2 sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(Yqf s x z rec Rx(Y3D start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YWF start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3t _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yp8 s x z ev msg Saved(conj Low High))).
- exact(proj2(YFm start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qc1b.

Module Qc1c.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QCx Qo3 QbbM QJj QZ1 Qby0 Qby1 Qby2 Qb7z Qby3 Q6d Qbb8 Qhl Q0S QQ6 QbfV Q8t QH6 Qx2 QbVi Qbck QVs Qar QT Qke Qb3 Qan QaJ QbF Qap QaF Qf5 QwN QaC QaU Qpd QXU Qk3 QaN QQ QaL Qbm Qab Qai Qcu Qcg QJ Qac Qag Qaa QN QG Qaz Qa6 Qef Q5h QbP QbY QbSx Qbm9 Qc1b Qc19 QKx Qbc7 Qbq.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YhQb sel(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached YA s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->YcB bs tx msg fence first s ev ->
YoD s ev rec ->
(exists tail root stack,YaK s ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path Yjh(YCs second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)YbB ls rt ->
reached(creation_body second)h YbB en ->Y0L u en mid y r ->
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YAt s pre ev rec ->Yey bs tx msg fence first pre ->Q pre ->
evaluate(YbB,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YgkI en mid ev bs tx msg fence first o ->
YhPt s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
YhPt s y bs pl rows n bo arr tx log buf address msg fence first lo kb sel/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj y).

Theorem YhQc sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YG<=w2n pl ->
YhQb sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YhPt s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old
Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(YgyY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhPv s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
YjM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjZ bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhKd s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaW rr ->
YhPt s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros pre rr Prefix Fl0.
destruct(Yj9 s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydn in Equal;
change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YhQa s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))as(((_& ((Data&_) &_)) &_) &_&Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
destruct(YQb h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAx _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Ynn bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbB,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o&Body&Flow&Throw).
{ destruct(YgZf en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YhPu s pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sel Before After Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YhZ pre y ev rec(f_equal(@Yy _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(Yj9 s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydn in Equal;
change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhKc s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YOs _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgkJ en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qc1c.

Module Qc1d.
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
Import Parameters SourceSemantics.
Import extra.
Import Qhh QXq Qb6 QT QU Qan Qu4 QQ QbT QbE9 Qai QJ Qac Qag Qaa QN Qaq QdF QG Qad Qbea QRD QbeN QSs Qab QFs Qbp QrX QbhK QCe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YhQd input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u/\Ya u(strlit "addr")ca/\
Tables u/\Ycb u bs tx msg fence first ca/\YrJ s u bs tx msg fence first/\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\YrJ s z bs tx msg fence first).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb9 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YgpI input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New&Keep&Words).
exact(conj New(Yp2 s g z _ _ _ _ _(YvF s g _ _ _ _ _ E)Keep)). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
pose proof(Yp2 s z u _ _ _ _ _ Own(Yxt z u _ _ _ _ _ hp top Frame))as Step.
exists u,last,v.
exact(conj At(conj A(conj New(conj(Yb9 s u _ _ _ _ _ _(fun X R=>proj1(Step X R))Key)
(conj Step(conj Body End)))))).
Qed.
End Qc1d.

Module Qc1e.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qeb QaA QaB Qhh Qb6 QbeV QVS QY QT QU QQ Qac Qag QiD QzR Qaq QdF Qas QaQ Qad Qbt QaW Qcp Qay Qae QCe.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdX 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem YhQe {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Ycb s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
YrJ s t bs tx msg fence first.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypb in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&
Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybl s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;
change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yk9 s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)
as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yx row))
by(change(Yj(Yl en)tx 56=Word(Yx row));rewrite Entry;exact Cell).
pose proof(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(YhG s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgVj en bs tx msg fence first addr created_row hp row
(Yb9 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX.
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2m en(Yx row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf2p en fin bs tx msg fence first created_row(Yx row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post&Protected&_).
split.
- exact(Ya1 fin(empty_locals mid)bs tx msg fence first Exit X
(Yd0 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros ptr len Part _ q CellIn.
change(memory(Yl mid)q=memory(Yl s)q).
rewrite Exit,<-Entry.
exact(Protected ptr len q(or_intror Part)CellIn).
Qed.
End Qc1e.

Module Qc1f.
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
Import Parameters SourceSemantics.
Import extra.
Import Qhh QbeX Qbeb Qya QQQ Qben Qbff Qb6 Qbep Qx2 QeE Qar QT Qan QaJ QFs QEe QaC QQ Qa8 Qab Qai QJ QaV Qaa QN QdF QG Qc1d Qc1e QbhM QCe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem launch_trace input ctxt s0 k d kb(entry z:S)ca lower m
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_start_child)entry ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->
storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped entry ->Ybu entry bs pl rows n bo arr tx log builder msg fence first ->
Ycb entry bs tx msg fence first ca ->
FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
creation_trace entry ca z ->
YrJ entry z bs tx msg fence first.
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp
(a&b&c&v0&e&f&A& (Del&_&rv&Done) &B& (Mark&Addr0&val&Mk) &E& (Visit0&Arg&ret&Run) &F).
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta&Ka).
destruct(Ygi3 input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site(Yn _ _ _ _ _ _ Dispatch Del)eq_refl Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)
as(Tb&Kb&Step&High&Msg).
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(YSf c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)
as(Tv&Pass0&Hi0&_).
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv
(Yb9 c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(YaO _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YhQd input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))
as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Body&End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&Block&_).
destruct(Ylp input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite Block in BG;injection BG as<-.
rewrite<-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YgpL en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)
as Write.
refine(Yp2 entry a z _ _ _ _ _(YvF entry a _ _ _ _ _ A)_).
refine(Yp2 a b z _ _ _ _ _(proj2 Step)_).
refine(Yp2 b c z _ _ _ _ _(YvF b c _ _ _ _ _ B)_).
refine(Yp2 c v0 z _ _ _ _ _(YhQe c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)_).
refine(Yp2 v0 e z _ _ _ _ _(YvF v0 e _ _ _ _ _ E)_).
refine(Yp2 e en z _ _ _ _ _ Own _).
exact(Yp2 en fin z _ _ _ _ _(proj2 Write) (YvF fin z _ _ _ _ _(eq_trans F End))).
Qed.
End Qc1f.

Module Qc1g.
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
Import QFa Qhh QPq Qbk0 Qbk1 QB2 Qbmh Qbme QI0 Qbmd Qef Qb6 Qx2 Qbmf Qar QY QT Qda Qci QcR Qjt Qan QZ Qap QaF Qaj QaC QbI QQ QbT Qab Qai QAU Qaf QJ Qac Qaa QN QdF QG Qc1U Qc1V QQ0 QCe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma YhQf sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->
YrJ pre entry bs tx msg fence first ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first recipient ->
Ready final/\YrJ pre final bs tx msg fence first.
Proof.
intros D start U P Sys Main Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhQR pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yb9 entry p _ _ _ _ _ _(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygin input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(Yp2 pre entry p _ _ _ _ _ Prior(YvF entry p _ _ _ _ _ E))as Initial.
pose proof(YhQS input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YhQO pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _
(YhQM pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbK _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfva input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(Yp2 pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qc1g.

Module Qc1h.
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
Import Parameters SourceSemantics.
Import extra.
Import QFa Qbmu Qbmv QOM QbyB Qbew QON Qbev Qbk1 QfJ Q6d Qw3 QxJ Qbff Qb6 Qblj Qbmc QEl Qah QiU Qcu Qac Qad Qav Qhh QbeU Qbf6 Qbxt Qbmw QbyA QPc Qben QblE Qbk0 QB2 Q5h Qef Qx2 QbVi Qar QY Qgu QT QU Qb3 Qan QaJ QZ QbF Qap Qbh QbY QFs QaC QQ Qa8 QbP Qab Qai QAe QJ QaV Qag Qaa QmS QN QkE QdF QG Qaz Qbi Qc1g QCe Qaq QRj.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhQg(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached YA s YfE z/\evaluate(YfE,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiP z(strlit "csnap"::YfD) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yay a ev rec/\Yay z ev rec/\
YoD a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynb s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ynb s last bs pl rows n bo arr tx log buf address msg fence first lo kb/\
YrJ z last bs tx msg fence first.

Theorem YhQh input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
Ycj s ->YhQg boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold YhQg.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&
Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&
_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygii YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&
Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXb input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym1 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
split.
{
assert(Keys:forall key,In key Yrn ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Ynb s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgzN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(Yh0E z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:Ynb s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y7t s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
exact Last. }
assert(Initial:YrJ z entry bs tx msg fence first).
{ intros X R;split;[exact(proj1 Sw X R)|].
intros ptr len Part _ q Cell.
destruct R as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len Part)as(_&_&Bound0).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YB in Cell;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YhQf z bs pl rows n bo arr tx log buf msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Final).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
refine(Yp2 z final last _ _ _ _ _ Final(YgRK final last _ _ _ _ _ End _ _)).
- rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End Qc1h.

Module Qc1i.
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
Import Parameters SourceSemantics.
Import extra.
Import QbeU Qbf6 Qbxt Qbmw QbyA QPc Qben QblE QB2 QbVi Qgu Qbh QFs QAe QaV Qag QmS QkE Qbi Qc1f Qc1h QCe Qbk1 Qaq QbeP Qbmn Qbxz Qbc9 Qbcf QZ1 Qby4 Qbch Qhh Qbxv Qbxw Qbec Qby5 Qbmo Qby6 Qbcj Qbxu Qbxy Qbk0 Q5h QBY Qby9 Qbfb Qef QbmC Qx2 Qar QY QT QU Qau Qh7 Qb3 QrX Qan QaJ QZ QbF Qap QbY QaF Qf5 QaC QaU QbEJ Qcb Qbq QQ Qa8 QbP Qbm Qab Qai Qcu QJ Qac Qaa QN QdF QG Qaz Qi8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhQi(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached YA s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
Ygi4 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yay after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Ycb after bs tx msg fence first ca ->
YoD after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->
Q after ->Ynb s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb/\
YrJ after y bs tx msg fence first) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj y).

Theorem YhQj op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->YhQg start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YhQi start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhQi.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0F a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiF a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YgiZ en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwA input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhKO input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(YeV a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygis a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:YrJ a z bs tx msg fence first).
{ refine(Yp2 a en z _ _ _ _ _ _
(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(YiS a en bs tx msg fence first X R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
+intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr0 len I)as(_&_&Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YB in C0;lia. }
assert(EndStep:forall v,Yl y=Yl v ->
Ynb s v bs pl rows n bo arr tx log buf address msg fence first lo kb/\YrJ z v bs tx msg fence first ->
Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb/\YrJ a y bs tx msg fence first).
{ intros v E(L&H);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After v y E L).
- exact(Yp2 a z y _ _ _ _ _ Rel(Yp2 z v y _ _ _ _ _ H(YvF v y _ _ _ _ _ E))). }
destruct(Yghq en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(EndStep z E(conj Dz(YvF z z _ _ _ _ _ eq_refl)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yer z y ev rec(f_equal(@Yy _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(EndStep last(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfD ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfD List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfD List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfD List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgK a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(YiS a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc1i.

Module Qc1j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QCx Qbd6 QbbP Qhh QfJ Qbb8 Qw3 QHK Q0S QbbS Qbfb Qef Qblo Qblj Qx2 QEl Qar QT QU Qke Qb3 Qan Qap Qaj QaC QgL QQ Qa8 Qhz Qai QJ QaV Qac Qaa QmS QN QG Qa6 Qc1F Qc1P Qc1H QKx Qc1B QNC.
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

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhQk sel input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbB en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YIk en x ev ->
reached YbB en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
YkX pre post bs tx msg fence first sel.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YgkX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YIk pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIk;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeO s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 pre ws bs item(proj1 Cx)Placed)as(Low&End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(Y3r pre z post _ _ _ _ _ sel eq_refl _).
refine(Yib pre g z _ _ _ _ _ sel _ _).
{ refine(YhPx pre g _ _ _ _ _ sel(refund_memory pre g _)).
destruct Frame as(Gl&Dom&Byte&Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply Yp5;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd5 g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoN g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfZ g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhQ3 sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+assert(Key:Ycb g bs tx msg fence first target).
{ refine(Yb9 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(YiS en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yp5;[exact Fr|cbn in I;lia|lia]. }
destruct(Yk3 g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhQE sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qc1j.

Module Qc1k.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbbQ QYG QUv Qbb8 Q0S QbbS QH6 Qbvq Qx2 QbVi Qar QT QU Qke Qb3 Qap QaC Qa1 QQ Qab QJ Qac Qag Qbz Qadj QaR QN Qa6 Qc1J QKx Qc1H Qbxu.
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

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Theorem creation_warm_packet(start x t:S)ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya x(strlit "contract_address")ca ->
YwZ x(Yaa(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(YtF,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YkX x t bs tx msg fence first sel.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(Yj9 x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YtF in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnO p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnO extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(Y3r x z(set_locals(locals x)z)_ _ _ _ _ sel eq_refl
(YhQ8 sel x z ev rec YnO p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe)))).
Qed.
Definition YhQl(start:S)kb(post last:S)ev rec ca o:Prop:=
exists u w final,
reached after_sender post YgH u/\Yl u=Yl post/\
evaluate(YtF,u)=(None,w) /\reached after_sender post Yga3 w/\
Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX s w bs tx msg fence first sel) /\
record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yga3,w)=(o,final) /\Yl last=Yl final.

Theorem YhQm(start:S)kb(post last:S)ev rec ca o:
mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya post(strlit "contract_address")ca ->YwZ post(Yaa(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YkX s post bs tx msg fence first sel ->
YgZs post last o ->YhQl start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Warm.
destruct(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(YhE _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:YwZ u(Yaa(memory u)ev 168)ca).
{ change(YwZ(Yl u)(Yaa(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
pose proof(Yjb start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(YhKP s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(Yib s u w _ _ _ _ _ sel(Y3r s post u _ _ _ _ _ sel Eq Held)
(creation_warm_packet start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0)).
Qed.
End Loss.
End Qc1k.

Module Qc1l.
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
Import Qbg QbZW Qblo Qaj QaV Qcd Qag QmS QCx QbbT QYG Qbxu QfJ Qbb8 Qw3 Q0S QbbS Qbbh Qbmp Qblj Qx2 QEl Qar QT QU Qfb Qb3 Qan Qap QaC QQ Qa8 QR1 Qab Qai QJ Qac Qaa QaR QN QG Qa6 Qc1O Qc1k Qc1H QKx Qc1B QbmC QNC.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Theorem YhQn sel ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye4 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->Ya9 start ws ->Held en ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YkX en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(YkK o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)
by(exact(YiS en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YT4 x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(YhQD sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y3r en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(Yib en y last _ _ _ _ _ sel(Yib en x y _ _ _ _ _ sel(Yof en x _ _ _ _ _ sel eq_refl)Keep) (YhPx y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YhQo(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YSD v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX s v bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YSD,v)=(o,final) /\Yl last=Yl final.

Theorem YhQp input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhQl s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YhQo start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u&w&fin&_&_&_&At&Key&L& (LayoutX&Res) &_&High& (owns&R&Own) &Run&Exit).
destruct(Yga9 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgaT input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(Yg7 w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yq2 en z ws bs).
{ exact(Ygzo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(Yg7 w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(Y3r s z v _ _ _ _ _ sel eq_refl(Yib s en z _ _ _ _ _ sel
(Y3r s w en _ _ _ _ _ sel eq_refl Res)_)).
exact(YhQn sel ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(Yg7 w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhb w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcD s ev rec St)Q))).
- exists more;exact(conj(Yg7 z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qc1l.

Module Qc1m.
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
Import Qbbj QME QYG Qbxv QN7 QbbA Q0S QbmC QNC Qx2 Qar QY QU Qap Q0y QaC QQ Qhz Qab QJ Qac Qaa QaR QN Qc1l Qbxw Qc1B QKx.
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

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YhQq(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFW v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX s v bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YFW,v)=(o,final) /\Yl last=Yl final.

Theorem YhQr start kb post last ev rec ca o:
mapped post ->YH ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhQo s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX s v bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\YvU ev rec v last/\refund_path v last) \/
YhQq start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygaj ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YQk post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:YvU ev rec v final).
{ refine(YgYs ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjv List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhKU v final ev Fr(conj G(conj D(conj B W))))(YBI final last Exit))].
exact(Ywv ev rec v final last Back(YJw ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgaX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YQk post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(YX7 start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKU v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(Yib s v u _ _ _ _ _ sel(proj2 Lv)(YhPx v u _ _ _ _ _ sel(YhKU v u ev Fr Move)))as Held.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc1m.

Module Qc1n.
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
Import QbZW QfJ Qw3 Qbbo Qblo QEl Qaj QaV Qag Qfd QCx Qbbj QME QYG Qbxw Qbxx Qbbq Qbb8 Q0S QbbS Qx2 QbVi Qar QY QT QU Qke Qb3 Qan Qap QaC QQ Qa8 QR1 Qab Qai QJ Qac Qaa QaR QN QG Qa6 Qc1m Qc1P Qc1H QKx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem YhQs sel input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye4 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\
Held x/\C x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX en x bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(YkK o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Ygav input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(Yg7 en e bs tx msg fence first owns eq_refl R)Own))Le Get)
as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(Yg7 mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YT4 e bs tx msg fence first target
(ex_intro _ owns(conj(Yg7 en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaO _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ exact(Y3r en mid x _ _ _ _ _ sel eq_refl(Yib en e mid _ _ _ _ _ sel
(Yof en e _ _ _ _ _ sel eq_refl)
(YhQE sel input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T)))). }
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhb en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(YgxW input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YhQt(start:S)kb(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\
Live ev rec(ev+n2w 112)%w x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX s x bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit/\reached after_sender post gc_t2 z/\
Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YhQu input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhQq s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YhQt start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w&fin&At&Key&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(Ygay w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhQs sel input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(QbVi.Yjb start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(Yg7 w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as(x&exit&SiteX&KeyX&Held&Lx& (Sx&Rx0) &Keep&Rest&Done).
pose proof(conj Sx(Yib s en x _ _ _ _ _ sel
(Y3r s w en _ _ _ _ _ sel eq_refl Res)Rx0))as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YQk w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qc1n.

Module Qc1o.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qjg Qbbs Qbc0 Qbbz QlK QaV Qnx QaI QkE QCx Qbbj QME QYG QbZW Qbxy Qbbx QfJ Qbb8 Qw3 Q0S QbbS Qbc1 Qblj Qx2 Qbc4 QEl Qar QY QT QU Qke Qb3 Qan Qap QaC QQ QR1 Qab Qai QJ Qac Qag Qaa QaR QN QG Qa6 QiD Qc1n QKx Qc1H Qb6 Qbmr Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Theorem YhQv sel ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye4 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YbF o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
Yb6 en z bs tx msg fence first ->YkX en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(w&q&items&Work&_&Placed&_&Original&_).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(Yk2 o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Ykc input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeV en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgbN input ctxt s0 k en z lower ws hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)
U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
intros Pass X RX;split;[exact(Pass X RX)|].
intros ptr len q Part _ High Cell0.
destruct RX as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound0).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Bound0 ptr len Part)as(_&_&Top).
apply(window_low _ _ _ _ _ _ Out);unfold YB in Cell0;lia.
Qed.
Theorem YhQw sel(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ye2 s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YkX s t bs tx msg fence first sel.
Proof.
intros M RM Q A Run X RX.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof(Yid s bs tx msg fence first _ X RM RX)as Tables.
destruct(Ygb2 s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post&Keep).
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len q I _ High Cell;apply(Keep msg);split;[unfold YB in Cell;lia|exists ptr,len;exact(conj(or_intror I)Cell)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YhQx(start:S)kb(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\
FLOOKUP(locals z)(strlit "deployable")=Some v/\
Live ev rec(ev+n2w 112)%w z/\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\YkX s z bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YhQy input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->aligned 3 ca ->
YhQt s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YhQx start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x&exit&z&v&final&At&Key&L& (Stored&Res0) &Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\YkX s u bs tx msg fence first sel/\Yq2 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Px&Band&Keep).
refine(conj(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yy HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(Yg7 a b _ _ _ _ _ _ E H)(conj(Y3r s a b _ _ _ _ _ sel E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Pm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YT4 m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygzz ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(Yib s m y _ _ _ _ _ sel Pm
(YhQw sel m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write))as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La&Ra&Pa&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held&Hb&Lb).
pose proof(Ygzy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(Yib s a b _ _ _ _ _ sel Pa
(YhQv sel ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held))as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Pz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YQk x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qc1o.

Module Qc1p.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QkP QCx Qhh QB2 QRD Qbbn QfJ Qbb8 QbeN Qw3 QHK Q0S QbbS Qef Qb6 Qbbo Qblo Qbfa Qblj Qx2 QEl Qar QT QU Qb3 Qan Qap Qaj QaC QgL QQ Qa8 QR1 Qai QJ QaV Qac Qag Qaa QaR QN QkE QG Qad Qa6 Qc1F Qc1P QKx Qaq.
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

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhQz sel input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Ycv bs tx msg fence first u addr/\Live ev rec a u/\YkX x u bs tx msg fence first sel/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z/\YeP g z bs tx msg fence first/\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yb9 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Key.
destruct(Ygav input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(Yk3 g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(YeV g ev rec St)as(sp&Sp&Low&Cap).
destruct(YgkW input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yd5 g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoN g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgTX input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(YfZ g bs tx addr Reads KeyArg)as(Kp&Kb).

exact(Y6y input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YghY x t rv addr M Arg _ Run)as Case.
2:destruct Case
as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(Ygau s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(Yg7 x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgK z u _ _ _ _ _ addr Keep).
apply(Ylm bs tx msg fence first g z addr Preserve).
exact(YgK x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode). }
assert(HeldU:YkX x u bs tx msg fence first sel).
{ refine(Yib x g u _ _ _ _ _ sel(Yof x g _ _ _ _ _ sel E)_).
refine(Yib g z u _ _ _ _ _ sel _ _).
2:{ intros X RX;split;[exact(Keep X RX)|].
intros ptr len q Part _ HighQ CellQ.
destruct RX as(h&_&_&_&H&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
destruct(Fit ptr len Part)as(_&_&Bound).
apply(fresh_low _ _ _ _ Out);unfold YB in CellQ;lia. }
pose proof Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd5 g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YoN g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfZ g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhQ3 sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr).
+pose proof(Yb9 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(Yk3 g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhQE sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk2 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhb x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
enough(Band:Yq2 g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd5 g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YoN g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfZ g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgxP input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yb9 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(Yk3 g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgxW input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(YeV s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qc1p.

Module Qc1q.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjg Qhh QbkG Qbk0 QhF QfJ Qw3 Q0S Qef QbNA Qx2 QZF Qtz QEl Qar QT QCB QU QrP QaJ Qap QEe QaC QQ Qa8 QJ Qaa QN QG Qaz QbYd QbhM QCe.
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

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhR0 input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)u ->
mapped start ->w2n(YE bs)+64<=w2n log ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
YrJ u t bs tx msg fence first.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y3R u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ylp input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:Yow tx addr \/Ycb u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct Kind as[SepKey|Created].
- exact(proj2(YgUU u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg SepKey Run)).
- exact(proj2(YgpL u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Created Run)).
Qed.
End Loss.
End Qc1q.

Module Qc1r.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeK Qbxz Qbbj QME Qbxw QbmC QIF QFa QYG Qby5 Qbk0 Qbk1 QB2 QBY Qby7 Qby8 QOu Q0S Qbfc Qef Qb6 Qx2 QbVi Qar QY QT QU Qb3 Qan QaJ QZ Qap QaC QQ Qa8 Qab Qai QJ Qac Qag Qaa QaR QN QkE QdF QG Qaz Qc1o QKx Qc1B Qc1H Qc1p Qc1q.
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

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YhR1(start:S)kb(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\
Live ev rec(ev+n2w 112)%w en/\YkX s en bs tx msg fence first sel/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YhR2 start kb(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhQx s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YhR1 start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p&v&final&At&CA&Val&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YghR x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YghU u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgaX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YQk p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YX7 start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKU p en ev Fr G)Stored)as Storage.
pose proof(Yib s p en _ _ _ _ _ sel Res
(YhPx p en _ _ _ _ _ sel(YhKU p en ev Fr G)))as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ylm bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YhR3(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first/\
Yay after ev rec/\YkX s after bs tx msg fence first sel/\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynb s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym1 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
Ycv bs tx msg fence first after addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YhR4 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->
reached YA d after_sender post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YhR1 s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
exists hit,YhR3 start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Res&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YhQz s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u&t&v&At&A&KeyU&Lu&Ry&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
pose proof(YhR0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as Rel.
destruct(YhKk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgkZ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeL u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yer t after ev rec Data St)|].
split.
{ refine(Y3r s t after _ _ _ _ _ sel E
(Yib s u t _ _ _ _ _ sel(Yib s en u _ _ _ _ _ sel Res Ry)_)).
intros X RX;destruct(Rel X RX)as(Rt&Fix0);split;[exact Rt|intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell)]. }
split;[exact(Yjb start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y7t s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QOu.Yle(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(YeV s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygy t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgK u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qc1r.

Module Qc1s.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import alignment.
Import QbeP Qbmn Qbxz Qbc9 Qbcf Qby4 Qbch Qhh Qbxv Qbxw Qbec Qby5 Qbmo Qby6 Qbcj Qbxu Qbxy Qbk0 QBY Qby9 Qbfb QbmC QY QU Qau Qh7 QrX QZ QbEJ Qcb Qa8 QdF Qi8 Qc1i Qc1c Qc1j Qc1r Qc1k Qc1l Qc1m Qc1n Qc1o Qc1B QCx Qo3 QbbM QJj QZ1 Qby0 Qby1 Qby2 Qb7z Qby3 Q6d Qbb8 Qhl Q0S QQ6 QbfV Q8t QH6 Qx2 QbVi Qbck QVs Qar QT Qke Qb3 Qan QaJ QbF Qap QaF Qf5 QwN QaC QaU Qpd QXU Qk3 QaN QQ QaL Qbm Qab Qai Qcu Qcg QJ Qac Qag Qaa QN QG Qaz Qa6 Qef Q5h QbP QbY QbSx Qbm9 Qc1b Qc19 QKx Qbc7 Qbq.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YhR5 sel op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->YhQi start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YhQb sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhQb.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Initial.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhQk s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as SenderStep.
pose proof(YhKj s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgkX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
pose proof(Yib s pre _ _ _ _ _ _ sel(proj2 Initial)SenderStep)as Wpost.
assert(Write:forall ev0 rec0 q,Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev0 rec0(ev0+n2w 112)%w q ->
YkX s q bs tx msg fence first sel ->
YhPt s q bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros ev0 rec0 q((_& ((Data&_) &_)) &_)Res;split;[|exact Res].
intros ws item labels _ _ Rows Cache;exact(conj(proj1 Data labels Rows)(proj2 Data ws item kb Cache)). }
destruct(Ygzm _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaW r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YhPy s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(Write ev rec _ LivePost Wpost)Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygbk h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc0 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start _ YA M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb4 h Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgdJ h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdN h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhQp s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(YhQm s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Warm))as Alive.
destruct(YhQr s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaW r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YhPy s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(Write ev rec _ Lv(proj2 Sv))Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhQu s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(YhQy s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(YhR2 s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhR4 s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Wafter&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ygha after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygzl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaW r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YhPy s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(conj Step Wafter)Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVh prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Ok:(Ynb s y bs pl rows n bo arr tx log buf address msg fence first lo kb/\
QCe.YrJ after y bs tx msg fence first) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj y)).
{ destruct Ok as((Last&Rel) &Err);split;[split;[exact Last|]|exact Err].
refine(Yib s after y _ _ _ _ _ sel Wafter _).
intros X RX;destruct(Rel X RX)as(Ry&Words);split;[exact Ry|intros ptr len q Part _ H0 Cell;exact(Words ptr len Part H0 q Cell)]. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ygi6 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YRW _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgdP _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Ypy s after ev rec _ _(proj2(proj2 Chain)) (proj1(YpO _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc1s.

Module Qc1t.
Import QcB QdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QblM Qbuj Qbv3 Q6d Qga QbvR Qbv9 QbvA Qbv7 Qbv6 Qok QvS Q8t Qx2 Qdg QT Qau QT7 Qan QaX Qbe QcO QaC QbB Qa4 QQ QaL Qcm Qai QaE QJ Qju Qaa QN QG Qat Qaz Qd0 Qav Qar QlT QbuC QbvU Qab QbvV QbwF Qa8 Qc4 Qbwd QbxG QpV Qbyu QbxH Qo3 Qhl Qbqv QWI QbY QbR7 Qbz0 QbzU Qbyv QbzX Qc04 Qzg Qc05 Qbry QbzV Qc0Z Qc11 Qc13 Qc17 Qbad Qbvb QkN Qc0H Qc18 Qc19 Qc1A Qc1M QbSx Qb7z Qpd QbVi Qac Qb4 QaJ QaF Qcz Qae Qad.
Import ListNotations.
Import Qc1Y QbVm Qc1c Qc1s Qc1i Qc1h.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Head:=(YfA start bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YhR6(x:S):Prop:=
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YAm bs pl rows n bo arr tx log buf address msg fence first lo start x/\
Yey bs tx msg fence first x/\Y8 x/\YlJ x/\
Yfy x bs pl rows n bo arr tx log buf address msg fence first lo/\
exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yee=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation RH:=(YtB(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).

Lemma YhR7 cut input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->Y07 start pl ->
YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YqX head cut ->
(exists depth,Yze 1 head=Some depth) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut<clock x ->YhR6 x) ->
YhFP start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhEu/\
YhE9 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YhEu head cut.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib OriginHead PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past(depth&Meter)Prior.
assert(Move:YhFd head cut YhR6).
{ intros a b Pr On Run Next Lt Va Vb Old.
destruct(YaN YI YV(dec_clock a))as(j&W).
apply NNPP;intro Bad;apply Bad.
assert(Case:YhFl YhEu(dec_clock a)b j).
{ destruct Va as(Ga& (Sep&Bank&Joint) &Ready&Arena&Fuel&Good&kb&Early&Key&Layout).
pose proof(YhFk bs pl rows n bo arr tx log buf address msg fence first lo start head a b j Mh B After Pr Sep Ready Good Run W Old Bad)as Pending.
destruct(YeQ a On)as(w&Enter&Pos&Cl).
pose proof(Yn _ _ _ _ _ _ Path(Yck head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Sep,Bank,Layout.
exact(YhGA input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M(Yae guestAst _ s0 D)U P Sys MainIter Time Sep Bank Fuel Joint SP Nib OriginHead(ex_intro _ driver Path)PL B After O BA Low KeyGap Early Ga Key Older Above Stop Ready Layout Old Bad Arena Good Run W
(proj2(proj2(proj1(proj2 Vb))))Pending). }
pose proof(path_mapped _ _ _ _ Mh(Yck head a Pr))as Ma.
destruct(YhGI(dec_clock a)b j Ma Run W Case)as[Finish|Launch].
- destruct Va as(Ga&Boundary&Ready&Arena&Fuel& ((_&Active) &_) &_).
pose proof(proj1(proj2 Vb))as Target.
destruct(YeQ a On)as(w&Enter&Pos&Cl).
pose proof(Yn _ _ _ _ _ _ Path(Yck head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary,Target.
refine(YhJR input ctxt s0 k lower sys head a bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address b j
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Ga _ Boundary Ready _ Old Target Run Next Finish).
+destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl).
+destruct Boundary as(_&_&Joint).
destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w0&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia.
- destruct Va as(Ga& (Sep&Bank&Joint) &Ready&Arena&Fuel&Good&kb&Early&Key&Layout).
exact(proj1(YhHX start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys a b kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On Sep Bank Joint
Ga Ready Good Layout Arena Fuel Old Launch)). }
assert(AtCut:forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
clock y=cut ->source_work YI YV(dec_clock x)=Some j ->
YhFl YhEu(dec_clock x)y j ->Head y/\YbR start y/\RH y).
{ intros x y j Pr On Run Next End W Case.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Lt:cut<clock x)by lia.
pose proof(YhFe head cut YhR6 depth Meter Prior Move x Pr On Lt)as Old.
pose proof(Prior x Pr On Lt)as Hist.
destruct Hist as(Gx&Boundary&Ready&Arena&Fuel&Logs&kb&_&_&Layout).
enough(All:Yvh start y bs tx msg fence first/\ (forall e c older,YaK y e c older ->Y0i y older bs pl rows n bo arr tx log buf address msg fence first lo) /\YbR start y/\RH y).
{ destruct All as(Sep&PostTail&Both);split;[exact(conj Sep(conj(Yh6w y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj2 Both))PostTail))|exact Both]. }
destruct(classic(YbS(dec_clock x)y j))as[Finish|Other].
2:{
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
destruct(YhGI(dec_clock x)y j Mx Run W Case)as[Finish|Launch];[contradiction|].
pose proof(YhHX start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On
(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary))Gx Ready Logs Layout Arena Fuel Old Launch)as History.
assert(Writes:forall ev rec tail,YaK x ev rec tail ->
YhPo bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail).
{ intros ev rec tail Chain.
refine(YhPw bs pl rows n bo arr tx log buf address msg fence first lo start x y kb ev rec tail
Mx B After(proj1 Boundary)Chain Layout Logs Launch _).
intros pc b u en Site Fetch Call Same Kind.
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Fund:YuX start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Layout,Fund.
destruct(classic(w2n b=240 \/w2n b=245))as[Create|NotCreate].
{ pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Sub.
pose proof(Ypn _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))as J.
pose proof(Yjb _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as Ly.
pose proof(YvV bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hlog.
assert(Floor:w2n YG<=w2n bs)by lia.
refine(YhQc _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(Y7I msg tx x en eq_refl(proj1(proj2 Gx))) (Ynn bs tx msg fence first x en eq_refl Ready)
Ly Hlog SP _).
refine(YhR5 _(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(YhQj(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(YhQh input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After Ly Hlog _).
destruct(proj1(proj2 J))as(e&cr&aa&ak&Fr&Lo0&Gap&Stack&_).
exists e,cr;exact(conj Fr(conj Lo0(conj Gap Stack))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Paid].
2:{ exact(YhQX _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap ltac:(tauto)Fetch Call After B
(Ypn _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))
(Y7I msg tx x en eq_refl(proj1(proj2 Gx))) (Ynn bs tx msg fence first x en eq_refl Ready)
(Yjb _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(YvV bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP). }
refine(YhQB _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B
(Ypn _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))
(Y7I msg tx x en eq_refl(proj1(proj2 Gx))) (Ynn bs tx msg fence first x en eq_refl Ready)
(Yjb _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP _).
pose proof(Yck head y(prefix_next head x y Pr On Run))as Loop.
destruct(Ymq(set_clock k s0)y Yca lower M(Yae guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path Loop))ltac:(lia))
as(h&fp&sp& (Hp&_) &_&Hi&_&_&_&Al&_).
exists h;split;[change(Yo(Yl u)h);rewrite<-Same;exact Hp|exact(conj Al Hi)]. }
pose proof(YhP0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On
(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary))Gx Ready Logs Layout Arena Fuel Run Launch)as(Origin&BankFn).
pose proof(YhPk start x y lower M ltac:(rewrite Start;exact(Yae _ _ _ D))U P ltac:(lia)
(proj1(proj1(proj1(proj1 Boundary))))ltac:(lia)
(fun e r fs C=>let facts:=proj2 History e r fs C in conj(proj1 facts) (proj2(proj1(proj2 facts))))Origin)as PlacedBank.
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
destruct(launch_step bs pl rows n bo arr tx log buf address msg fence first lo start x y hp
Mx Hp(proj1(proj1 Boundary))Launch History PlacedBank
(fun ev A Diff c r H Cr=>YhOO y c r(YQ _ _ _ _ Run Mx)
(proj2(Origin ev A Diff r Cr)c H))Writes)as(Sep&Tail).
pose proof(YhPi start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
input ctxt s0 k lower sys cut x y kb D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order
Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs(proj1(proj1 Sep))Launch)as Placed.
pose proof(BankFn PlacedBank Placed)as Bank.
split;[exact Sep|split;[exact Tail|split;[exact Bank|]]].
refine(YhM0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
input ctxt s0 k lower sys cut x y kb j D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order
Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs Sep Bank Run W Case _).
contradiction. }

assert(Small:w2n msg+176<=scratchStart).
{ destruct Boundary as(_&_&Joint).
destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w0&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w G Pos Tick))as MainIter.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary|- *.
assert(Live:Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x).
{ destruct Logs as((_&Active) &_).
destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(YhN6 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Old Run Next Finish)as Payload.
pose proof(YhNA input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Old Payload Run Next Finish)as Partition.
assert(Full:Yuw(set_clock k s0)y).
{ refine(YhN8(set_clock k s0)head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y lower j
M(Yae guestAst _ s0 D)U P ltac:(lia)Mx Gx Live Fit Small B After LogLow Older
(proj1(proj2 Boundary)) (proj1(proj1(proj1 Boundary)))Partition _ Run Next Finish).
exact(Yh95 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready). }
split.
- exact(YhO0 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Full Run Next Finish).
- split.
+exact(finish_tail input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Full Run Next Finish).
+exact(YhIP input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yae guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready(proj1 Full)Small Run Next Finish). }
split.
2:{ refine(YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first start sys head cut YhEu(proj1 M)Mh Sys Path _).
intros x y j Pr On Run Next End W Case;exact(proj2(proj2(AtCut x y j Pr On Run Next End W Case))). }
intros x y j Pr On Run Next End Gas Sep Bank W Cases.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Lt:cut<clock x)by lia.
pose proof(YhFe head cut YhR6 depth Meter Prior Move x Pr On Lt)as Old.
enough(Case:YhFl YhEu(dec_clock x)y j).
{ destruct(AtCut x y j Pr On Run Next End W Case)as(H&K&_);exact(conj H K). }
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|[_ Conflict]])].
- now left.
- right;split;[exact NC|exists pc,b;tauto].
- exfalso;exact(YhFW(dec_clock x)(YhFf x(dec_clock x)eq_refl Old)Conflict).
Qed.
End Switch.
End Qc1t.

Module Qc1u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbW0 QbWM QG Qb5 QaL Qai Qac QJ Qaf Qaa QN QT Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Q0f QaF QY Qb8 QbQ8 Qb8R QbM QaR.

Theorem YhR8 input ctxt s0 k b sys fin rv lower bs tx msg fence first owns head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b body sys ->Yl sys=Yl b ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
reached body sys driver head ->Y7 head bs tx msg fence first owns ->
(forall ev,YF head ev ->Yad head ev) ->
(forall ev,YF head ev ->Yj head ev 112=panSem.Word msg) ->
YJR head bs tx msg/\(forall ev,YF head ev ->Ybg head ev msg).
Proof.
intros D start Beacon System Frame U P Exec Cut At Group Buf Slot.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(YgOG input ctxt s0 k b sys lower D Beacon System Frame Time U P)
as(bo&arr&pl&rows&n&bs1&_&_&Run).
destruct(Run fin rv Exec Cut)
as(after&last&ev&m&before&returned&out&tx1&log&builder&f&tab&_&Site&Child&Branch&Inc).
destruct Branch as(launch&en&mid&r&h&done_&ret&target&Path&_&_&_&_&_&_&_&_&Head&_&_&_&_&Ix& (rec&acc&store&Fr&Low&Gap&Stack&Linked) &_&_&_&Ptr&_).
assert(h=head)by exact(YWM sys h head(YP _ _ C _ _(Yn _ _ _ _ _ _ Beacon System))
(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Head))At);subst h.
pose proof(proj1 Stack)as Active.
rewrite(Slot ev Active)in Ptr;injection Ptr as<-.
pose proof Group as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof Linked as((hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Bs' &Ts' &_) &_&Links).
rewrite Bs in Bs';injection Bs' as<-;rewrite Ts in Ts';injection Ts' as<-.
split.
- apply(YQz head bs pl rows n bo arr tx log builder msg f tab).
split;[exact Ix|split].
+exists ev,rec,acc,store;exact(conj Fr(conj Low(conj Gap(conj Stack Linked)))).
+exists ev,rec;exact(conj Fr(conj Gap(conj Stack(Buf ev Active)))).
- intros c E;unfold YF in E,Active;rewrite Active in E;now injection E as<-.
Qed.
End Qc1u.

Module Qc1v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw0 Qcc Qtc QaA QbG QcW QEY Qacd Qar Qeh Qb7 Qavv Qiy Q8d Qaw1 QVA Qai QaB QbV QaV QbO Qfc QY QaL QU QZ QlI Qae QaF Qaa Qac QN QT Qaf QJ QQ QG QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qb4J Qb4Q Qb4R Qb4U Qb4V Qb4W Qb4b Qb4c Qb4d Qb4e Qb4j Qb5R Qb5T Qb5U QbpJ QbpK QbpL QbpM Qb4S Qb4T QbpR QbpS QbpT QbpU QbpV QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbib QbpN Qb5S Qb5V QbpO QbpP QbpQ.

 

Import Qaq Qjs Qf8 QavE.
 
Import Qbpr Qb4a Qb4Y Qb4t Qb4u Qavv QaN Qch QgH QaB QV1 QaL Qb7 QZ Qap.
 
Lemma YhR9 {F}(post launch:state 64 F)rec:
code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+24<dimword 64 ->
caller_path(Ykz "frame_start")Ycg launch prepared post ->
forall a,w2n a<scratchStart ->memory launch a=memory post a.
Proof.
intros C Cur Low Room Path.
destruct(YfH _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YTO _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia.
Qed.
 


Import Qb4y Q6H Q5q Qxw QRu QaC Qb4j Qbi.
Lemma YhRA input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->lower<=clock sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y7T sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n log.
Proof.
intros D start Out Site Time U P Prior Geo J.
pose proof(Yeua _ _ _ _ _ _ _ _ Prior)as((Bs&_) &_).
destruct(YeYD input ctxt s0 k sys lower bs tx D(Yn _ _ _ _ _ _ Out Site)Time U P Bs(system_builder_storage_key _ _ _ _ _ _ Geo))
as(log' &bo' &B80&_&_&G).
destruct(G _ sys(reached_root _ _))as(J' &_).
rewrite J in J';injection J' as ->;exact B80.
Qed.
End Qc1v.

Module Q2h.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao QbN Qaj Qau Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qad ProtectedGlobal.
Import QEj Qby QcB QdI Qah Qbk Q5L Qam Qgx Ql3 QcG QcY Qdx Qeq.
Definition YhRB(p:prog 64):=match p with DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "get_account" /\g=strlit "get_code")|_=>false end.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Local Abbreviation sys_body:= (Yh guestFn_process_unchecked_system_transaction).
Definition YhRC(p:prog 64):=match p with Seq(panLang.Call _ f[]) (DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx" /\g=strlit "ext_code_of")|_=>false end.
Example system_after_record:
forallb(cut_entry YhT YhRC Yu5)(functions guestAst)=true/\
Ye7 YhT YhRC Yu5 QG.entry_call=true/\
Ye7 YhT YhRC Yu5 sys_body=false/\
forallb(YaG YhRC QcG.writer_family)(functions guestAst)=true/\
excludes_site YhRC QcG.writer_family Ytp=true/\
forallb(YaG YhRC YN9)(functions guestAst)=true/\excludes_site YhRC YN9 YpW=true/\
YhRC Yas=false/\YhRC(Seq YpW Yr4)=false/\YhRC sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcU QahC Qaa.
Example ext_floor_checks:forallb(YaG YhRB QcG.writer_family)(functions guestAst)=true/\YCI sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q2h.

Module Qc1w.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjY Qc1 Qic Qnl Qbs Qad Qai Qek QG QQ QN QT Qaf QJ Qar QfP Qaq.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YhRD {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock s ->YHd s bs pl rows n bo arr ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
forall a,YgS pl bo a ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run.
destruct(YtI start s t lower M B At U P Time Run)as(base&H&_&_&_&_&Keep).
destruct I as(hp&log&buf&items&r&H' &_&_&_&_&_&_&_&_&Ranges&_).
unfold Yo in H,H';rewrite H in H';injection H' as<-.
assert(Pl:YC2 bs pl rows n log bo arr buf pl 64)by(right;left;auto).
assert(Bo:YC2 bs pl rows n log bo arr buf bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Ranges _ _ Pl)as PFit;pose proof(Ranges _ _ Bo)as BFit;pose proof(w2n_lt base).
eapply(YeHG s t bs pl rows n log bo arr buf(buf+n2w 64)%w);try lia.
intros b len a Region[Low High];destruct(Ranges _ _ Region)as(L&_&E);apply Keep;lia.
Qed.
End Qc1w.

Module Qc1x.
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
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qave Qc1w QfP Qb5 Qbs Qcl Qaq Qae Qad.
Theorem YhRE input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last hp,reached body sys Yla ready/\evaluate(Yla,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
Yo ready hp/\w2n hp<=w2n Yz/\forall a,YgS pl bo a ->w2n a+8<=w2n hp/\memory ready a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeG0 start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&Mid&Fresh&Rest&Time&
Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YxU,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxU mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhE _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7h input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y4s start sys target M Base At Origin)
as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YQ8 true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx&hp&key&j&owner&tab&_&_&_&_&_&StartLog&LogEnd&BoEnd&_).
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
destruct(Yo0 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yva input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_&_&_&h0&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
pose proof(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(YeGC bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev D Out(Yn _ _ _ _ _ _ Site Visit)EntryCat
Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables&_).
destruct PostTables as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Ranges).
exists ready,last,h;split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|split;[exact Hp|split;[exact High|]]]]]].
intros a Field;split.
{ pose proof(proj1 S)as(_&_&PE&_);pose proof(proj1(proj2 S))as(ix&hp&key&j&owner&tab&_&_&_&_&_&_&_&BE&_).
pose proof(w2n_lt bs);pose proof(w2n_lt arr).
destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R& [LowCell HighCell]).
destruct(Ranges _ _(or_introl R))as(_&_&E);lia. }
change(memory post a=memory sys a).
transitivity(memory mid a).
- exact(YeHN input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev
D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime a Field).
- exact(YhRD start sys mid lower bs pl rows n bo arr M Base FreshSite U P TimeSys(proj1(proj2(proj2 S)))Fresh a Field).
Qed.
End Qc1x.

Module Qc1y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.

Import Qc1x QfP Qb5.
Theorem YhRF input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg,reached body sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\forall a,YgS pl bo a ->
w2n a+8<=w2n msg/\memory wrapper a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YhRE input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Out Site U P Cut Run S CellFit)as(ready&extlast&h&Ready&Ext&Exit&Cl&Ptr&High&Cells).
destruct(Yd7g YF9 Yla Yhe ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
destruct(Y0T sys ready wrapper h Ms(path_mapped _ _ _ _ Ms Ready)Ptr High Ready Route)
as(msg&Name&Low&_&Keep).
exists wrapper,last,msg;split;[exact(Yn _ _ _ _ _ _ Ready(YdO _ _ _ _ _ Route))|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Name|]]].
intros a Field;destruct(Cells a Field)as(Fit&Eq);split;[lia|now rewrite Keep by lia].
Qed.
End Qc1y.

Module Qc1z.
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
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Qc1y QfP Qb5 Qauq Qaur QmW.
Theorem YhRG input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg before last packet,reached body sys Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\Ya before(strlit "out")packet/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\Ya process(strlit "msg")msg/\
forall a,YgS pl bo a ->w2n a+8<=w2n msg/\memory process a=memory sys a/\memory before a=memory mid a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YhRF input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit)
as(call&end_&msg&CallSite&Wrap&Frame&Clock&Msg&Cells).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
assert(Time:lower<=clock call)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeN _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Ye9 val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YeFi wrapper returned msg ptr packet(proj1 Mw)Message Region Field Lo R)
as(process&mid&frame&result&z&stop&Process&Body&ResultAt&PostFrame&OP&Results&Final&Name&Room&Prefix&Fit&_).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
eexists process,mid,frame,msg,_,last,packet.
split;[exact(Yn _ _ _ _ _ _ E Process)|split;[exact Body|split;[exact Next|split;[reflexivity|split;[exact Remaining|]]]]].
split;[now rewrite Frame|split;[lia|split;[exact Name|]]].
intros a Cell;destruct(Cells a Cell)as(Low&Eq).
split;[exact Low|split].
- destruct Prefix as[_ _ _ _ _ _ _ _ Keep];rewrite Keep by lia;exact Eq.
- change(memory(Yl returned)a=memory mid a);rewrite Final.
change(memory z a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros off Small Same;subst a;rewrite Yq in Low by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeFk result z packet a(ValWord packet)(YP _ wrapper(proj1 Mw)_ _ ResultAt)OP Away Results).
change(memory(Yl result)a=memory(Yl mid)a);now rewrite PostFrame.
Qed.
End Qc1z.

Module Qc20.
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
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Qc1y QfP Qb5 Qauq Qaur QmW Qc1z QavT.
Theorem YhRH input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yfc before ->
(forall process mid frame msg,reached body sys Ych process ->
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) ->
Ya process(strlit "msg")msg ->
forall a,YgS pl bo a ->w2n a+8<=w2n msg ->memory mid a=memory process a) ->
forall a,YgS pl bo a ->memory before a=memory sys a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit At Process a Field.
destruct(YhRG input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv
D Beacon PlLocal Out Site U P Cut Run S CellFit)
as(entry&mid&frame&msg&prior&last&packet&Entry&E&Seen&_&_&_&_&Name&Cells).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
destruct incorporate_once_checks as(Closed&Scopes&Body).
assert(prior=before)by(exact(ProofBatch0070.QavT.YeGx YIV Yfc sys prior before Closed Scopes Body eq_refl(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site)))Seen At));subst prior.
destruct(Cells a Field)as(Fit&In&Returned).
rewrite Returned,(Process entry mid frame msg Entry E Name a Field Fit);exact In.
Qed.
End Qc20.

Module Qc21.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QJ QQ Qo0 Qa86 QcK Qbc QdI QDm QaD Qae Qaw QZ Qak Qay Qa0 QaG QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QDC QbJ.
Theorem YhRI {F}(s t:state 64 F)out hp:
mapped s ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(Ybf5,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Out Heap Before High Run a Earlier Away.
rewrite retention_checked,evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(eval s YbiQ)as[[[len]| | ]|]eqn:Len;try discriminate Run.
cbn[ValWord]in Run;destruct(negb _)eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. }
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Alloc&Rest& ->).
pose proof(proj1 M)as Code.
rewrite Code in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes&_&Arg& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as CZ.
destruct(YdT(set_locals ls(dec_clock s))z bytes val Code Arg Alloc)
as(dst&H&Fits&Bound& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst))in H;rewrite Heap in H;injection H as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st)in*end.
destruct(Ya4 _ _ _ _ Rest)as(mid&Copy&Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(YQ _(set_locals ls(dec_clock s))_ _ Alloc);exact M. }
assert(Dst:eval copy_start YbiR=Some(ValWord hp)).
{ unfold copy_start;cbn[YbiR eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start YbiQ=Some(ValWord len)).
{ unfold copy_start;cbn[YbiQ eval lookup_kvar set_var set_locals locals]in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(YbiX YbiR _ YbiQ copy_start mid hp len Mcopy Dst Ln High Copy)
as(Outside&Loc).
assert(OutM:Ya mid(strlit "out")out).
{ unfold Ya;rewrite Loc;unfold copy_start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(YbiS 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold YbiS;exact(Ybd mid _ _(n2w 40)OutM). }
assert(Value:eval mid YbiR=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(YbH _ _ _ _ _ _ OutAt Value Store)as(_&_&Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
change(memory u a=memory s a);rewrite Other.
- rewrite Outside;[exact(f_equal(fun m=>m a)Mem)|left;lia].
- congruence.
Qed.
End Qc21.

Module Qc22.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QZ QaDk Qc21.

Import Qbu QZ0 Qbq Qax QaD Qko Qa0.
Lemma YhRJ {F} (s t:state 64 F)r a:
code s=Yi ->evaluate(Ybf3,s)=(r,t) ->memory t a=memory s a.
Proof.
intros C Run;refine(YgR Ybf3 s a C _(Ybf3,s)(reached_root _ _)eq_refl r t Run).
split;intros;exfalso;match goal with H:reached Ybf3 s ?q ?st|- _=>
pose proof(YaT _ _(proj1 settlement_release_writes)Ybf3 s q st C
(eq_refl:excludes_site YdKq Yek9 Ybf3=true)H)as Bad;discriminate Bad end.
Qed.
Theorem YhRK {F} (start before finish:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybf4 before ->lower<=clock finish ->
evaluate(Ybf4,before)=(None,finish) ->
exists out floor,Ya before(strlit "out")out/\ FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord floor) /\w2n out+96<=w2n floor/\
forall a,w2n a+8<=w2n floor ->a<>(out+n2w 40)%w ->memory finish a=memory before a.
Proof.
intros M B Earlier Saved ParentAt Bound Run;pose proof(proj1 M)as C.
rewrite system_copy_pair_shape in Run;destruct(Ya4 _ _ _ _ Run)as(s&Copy&Release).
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseTime.
assert(CopyAt:reached QG.entry_call start Ybf5 before).
{ rewrite system_copy_pair_shape in ParentAt;eapply reached_child;[exact ParentAt|apply seq_left_run]. }
destruct(Ybfd QG.entry_call start C eq_refl eq_refl _ _ ParentAt)as(flag&Check&Trace).
destruct(Trace(Ybiv flag Check))as(out&entry&returned&tail&caller&Out&Entry&Return&Time&Code&Global&Conditions&Tail).
pose proof(evaluate_clock _ _ _ _ Copy)as ClockCopy.
pose proof(YbiM _ _ _ Return)as ClockWrapper.
destruct(YbiL start entry lower M B Earlier Saved Entry ltac:(lia))
as(hp&fp&sp& (Heap&_) &_&High&_).
pose proof(YAJ entry returned(ValWord out) (YP _ _ C _ _ Entry)Return)as(base&Same&Hp&_).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:YjA(Yks(w2n out+96))caller).
{ unfold YjA;rewrite Global.
exact(YbiO entry returned out(YP _ _ C _ _ Entry)Heap High Return). }
assert(TailCopy:reached tail caller Ybf5 before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(Ybiu tail caller before Ybf5(w2n out+96)Code Conditions Init TailCopy(proj1 output_retention_observer_checked))
as(floor&AtFloor&Lower&Upper).
exists out,floor;split;[exact Out|split;[exact AtFloor|split;[exact Lower|intros a Older Away]]].
rewrite(YhRJ s finish None a ltac:(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact(YP _ _ C _ _ CopyAt))Release).
exact(YhRI before s out floor(path_mapped _ _ _ _ M CopyAt)Out AtFloor Lower Upper Copy a Older Away).
Qed.
End Qc22.

Module Qc23.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab QcU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaDk Qc21.

Import Qbu QZ0 Qbq Qax QaD Qko Qa0 Qc22 QaNa QaD0 QaZ QcK Q57 QiQ QqY QaB QbL QaV Qaa Qad QZ.
Theorem YhRL {F} (start s t:state 64 F)lower out a ret:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->Ya s(strlit "out")out ->
(forall hp,Yo s hp ->w2n out+96<=w2n hp ->w2n a+8<=w2n hp) ->(forall hp:word 64,w2n out+96<=w2n hp ->a<>(out+n2w 40)%w) ->lower<=clock t ->
evaluate(YoH,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Away Time Run.
pose proof Run as Initial;rewrite system_mark_definition in At,Run.
destruct(YbNX _ _ _ _ _ _ _ _ _ At Run)as(mark&last&MarkRead&GuardSeq&Body&Mem).
rewrite Mem;destruct system_guard_sequence as(q&Q);rewrite Q in GuardSeq,Body.
destruct(YaD _ _ _ _ _(eq_refl:falls_through YbfB=true)Body)as(mid&Guard&Done).
pose proof(return_state _ _ _ _ Done)as ->;change(memory mid a=memory s a).
assert(GuardAt:reached QG.entry_call start YbfB(set_var(strlit "system_mark")mark s))
by(eapply reached_child;[exact GuardSeq|apply seq_left_run]).
destruct system_guard_definition as(g&G);rewrite G in GuardAt,Guard.
destruct(Yqd _ _ _ _ Guard)as[(w&E&NZ&Take)| ->];[|reflexivity].
pose proof(branch_run g YbfA panLang.Skip _ w E)as Edge.
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity]).
rewrite Z in Edge.
pose proof(reached_child _ _ _ _ _ _ GuardAt Edge)as LenAt;rewrite system_len_definition in LenAt,Take.
destruct(Yym _ _ _ _ _ _ _ _ LenAt Take)as(v&finish&_&Pair&Copy& ->).
lazymatch type of Copy with evaluate(_,?before)=_=>set(cut:=before)in*end.
assert(Floor:lower<=clock finish).
{ destruct(QaZ.returned_decl _ _ _ _ _ _ _ Run)as(m&end_&Ev&R&Eq).
rewrite MarkRead in Ev;injection Ev as<-. rewrite Q in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite<-G in Guard;rewrite Guard in R.
pose proof(return_state _ _ _ _ R)as End;rewrite Eq,End in Time;exact Time. }
destruct(YhRK start cut finish lower M B U P Pair Floor Copy)as(ptr&hp&Name&H&Fit&Kept).
assert(Ptr:Ya cut(strlit "out")out)by(unfold cut,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
unfold Ya in Name,Ptr;rewrite Ptr in Name;injection Name as<-;apply Kept;[exact(Older hp H Fit)|exact(Away hp Fit)].
Qed.
Theorem YhRM {F} (start s t:state 64 F)lower out a ret:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->Ya s(strlit "out")out ->
w2n a+8<=w2n out ->lower<=clock t ->
evaluate(YoH,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Time Run.
apply(YhRL start s t lower out a ret M B U P At Out);try assumption.
- intros;lia.
- intros hp Fit Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc23.

Module Qc24.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD0 Qc23 Qan Qcq QfQ Qcv Qdy Qao Qcs Qai Qah Qdv QbR QU Qad Qae QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YhRN:=
Eval vm_compute in call_closure 5000[]
(map strlit["alloc";"memcpy";"scratch_release";"frame_mem_release"]).
Definition YhRO f:=
existsb(fun name=>bool_decide(name=f))YhRN.
Definition YhRP:=
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].

Example system_mark_global_checks:
forallb(fun k=>keeps_key k YhRO YoH&&
forallb(Qah.entry_ok k YhRO)(functions guestAst))
YhRP=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhRQ {F}(start s t:state 64 F)lower out hp ret:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->
Ya s(strlit "out")out ->Yo s hp ->Ytn hp ->
evaluate(YoH,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
memaddrs t=memaddrs s/\be t=be s/\
(forall k,List.In k YhRP ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a).
Proof.
intros M Base Releases Pairs At Out Ptr Valid Run Cut.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(Yho YoH s t(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _) (proj1(proj2 Valid)))))Run)
as(top&Top&Grow).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)
(YoH,s)At eq_refl _ _ Run Logic.I(N.le_0_l _) (ex_intro _ hp(conj Ptr Valid)))
as(ptr&H&_&_&Align).
unfold Yo in Top;rewrite Top in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Top|split;[exact Align|split;[exact Grow|split;[exact Dom|split;[exact Byte|split]]]]].
- intros k In.
pose proof((proj1(forallb_forall _ _))system_mark_global_checks k In)as Checks.
apply Bool.andb_true_iff in Checks as(Body&Callees).
exact(Yap _ _ Callees(YoH,s)Code Body _ _ Run).
- intros a Older Away.
refine(YhRL start s t lower out a ret M Base Releases Pairs At Out _ _ Cut Run).
+intros stop Hstop _;unfold Yo in Hstop,Ptr;rewrite Ptr in Hstop;injection Hstop as<-;exact Older.
+intros;exact Away.
Qed.
End Qc24.

Module Qc25.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR Qad QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8.
Import panLang.
Import Qc24 QaD0 QfQ Qcq Qdy QaS Qaa QJ Qaf Qad QZ.
Example mark_keeps_bo:
keeps_key(strlit "bo")YhRO YoH=true/\
forallb(Qah.entry_ok(strlit "bo")YhRO)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhRR {F}(start s t:state 64 F)lower out hp ret bo arr idx bs pl rows n:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start YoH s ->
Ya s(strlit "out")out ->Yo s hp ->Ytn hp ->
w2n out+48<=w2n hp ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
YeCN s pl rows n bs ->Yn9 s bo(w2n arr+128)[(56,arr);(64,idx)] ->
evaluate(YoH,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YeCN t pl rows n bs/\Yn9 t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros M B U P Site Out H Valid Room Earlier BsEnd
(Bs&PlLow&PlEnd&Rlo&Rend&Row&Count) (Bo&BoEnd&_&Fields)Run Cut.
destruct(YhRQ start s t lower out hp ret M B U P Site Out H Valid Run Cut)
as(top&Top&Al&Range&Dom&Byte&Names&Keep).
assert(Word:forall(ptr:word 64)off,w2n ptr+off+8<=w2n out ->
Yj t ptr off=Yj s ptr off).
{ intros ptr off Lo;unfold Yj;apply Keep.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia. }
split.
- split;[rewrite Names by(now left);exact Bs|];repeat split;try assumption;rewrite Word by lia;assumption.
- split;[rewrite(Yap _ _(proj2 mark_keeps_bo)(YoH,s)(YP _ _(proj1 M)_ _ Site)(proj1 mark_keeps_bo)_ _ Run);exact Bo|].
split;[exact BoEnd|split;[exists top;split;[exact Top|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&D&Value);split;[exact Fit|split;[now rewrite Dom|]].
change(Yj t bo off=panSem.Word v);rewrite Word by lia;exact Value.
Qed.
End Qc25.

Module Qc26.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6.
Theorem YhRS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top msg fence first owns packet bytes:
mapped s ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->ceiling<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
Ptr Stop Grow Tables Own Packet Ceiling Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
destruct Tables as(hh&os&fs&ws&Hh&Al&Max&Before&TxEnd&Fence&Msg&FF&_&_&Bo&Tx&Warm&Gr&ND&Bounds).
change(Yo s hh)in Hh;unfold Yo in Hh;rewrite Ptr in Hh;injection Hh as<-.
assert(Full:forall r,List.In r(os++fs) ->Ybe s hp r/\Yav owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yhp s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(YuU s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Ync s hp dir parts records zones Dir b len Piece)as(_&_&End);pose proof(proj1 Reads b len Piece);apply Write;[lia|left;lia]. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(proj2 Reads index Name(conj Base(conj W(conj Wide Live)))b len Seg);destruct(Yda s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|left;lia]. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkD s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeFW s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qc26.

Module Qc27.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR Qad QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8.
Import panLang.
Import Qc24 QaD0 QfQ Qcq Qdy QaS Qaa QJ Qaf Qad QZ Qb37 QZE Qc25 QrN Qca QmQ Qby QY9.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc26 Qn6 QaR Qyk Q2v Qc24 QbG QaA QCE QaV.
Theorem YhRT input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys YoH mark ->evaluate(YoH,mark)=(Some(panSem.Return rv),last) ->
Yl fin=Yl last ->system_builder_geometry sys bs tx arr buf floor ->
YFj sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
Ya mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
YeCN mark pl rows n bs ->Yn9 mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
Y7 mark bs tx msg fence first owns ->Yys mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
YbP fin bo arr pl rows n bs cell.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0&key&j&owner&tab&_&_&_&_&_&_&_&_&_&Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as<-.
pose proof Read as(_&_&Sponge&_).
assert(Valid:Ytn hp).
{ unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(Yae _ _ _ D)as Base.
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(YhRR start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay&OutF).
destruct(YhRQ start mark last lower out hp rv M Base U P Site Out H Valid Done CutLast)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n out \/w2n out+(w2n stop-w2n out)<=w2n a) ->memory last a=memory mark a).
{ intros a Small Away;apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YeFZ mark last bs tx msg fence first hp top owns out _ Tables H Top AlTop Span Msg Own
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Same)as Tlast.
pose proof(YeFb mark last bs pl rows n bo arr tx log buf cell directory floor hp top msg fence first owns out _(path_mapped _ _ _ _ M Site)
Catalog H Top(proj1 Span)Tables Own Msg(Names _(or_intror(or_intror(or_introl eq_refl))))(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Dom Byte Same)as C.
pose proof(Yp3 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first out stop Tlast)as G.
destruct(Ymz input ctxt s0 k sys _ sys D Sys(reached_root _ _))as(b&B&Key).
rewrite Bs in B;injection B as<-.
pose proof(YP _ _(proj1 M)_ _ Sys)as Code.
assert(Mlast:mapped last).
{ destruct(evaluate_invariants _ _ _ _ Done)as(DomLast&_&_&_&_&_&CodeLast&_).
pose proof(path_mapped _ _ _ _ M Site)as Mmark;split;[rewrite CodeLast;exact(proj1 Mmark)|rewrite DomLast;exact(proj2 Mmark)]. }
apply(YyP last fin bo arr pl rows n bs cell Mlast Frame).
refine(YeHu sys last bs pl rows n bo arr tx log buf cell directory floor oldidx idx(w2n top)msg fence first Geo Journal Key Bs Log _ OutF Pay G C).
intros key0 Member;change(FLOOKUP(globals(Yl last))key0=FLOOKUP(globals sys)key0).
rewrite<-Frame;exact(Yep1 sys fin rv Code Run key0 Member).
Qed.
End Qc27.

Module Qc28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR Qad QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8.
Import panLang.
Import Qc24 QaD0 QfQ Qcq Qdy QaS Qaa QJ Qaf Qad QZ Qb37 QZE Qc25 QrN Qca QmQ Qby QY9.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc26 Qn6 QaR Qyk Q2v Qc24 QbG QaA QCE QaV Qc27 QY.
Theorem YhRU input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys YoH mark ->evaluate(YoH,mark)=(Some(panSem.Return rv),last) ->
Yl fin=Yl last ->system_builder_geometry sys bs tx arr buf floor ->
YFj sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
Ya mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
YeCN mark pl rows n bs ->Yn9 mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
Y7 mark bs tx msg fence first owns ->Yys mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
YbP fin bo arr pl rows n bs cell/\Yj fin bo 64=panSem.Word idx.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0&key&j&owner&tab&_&_&_&_&_&_&_&_&_&Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as<-.
pose proof Read as(_&_&Sponge&_).
assert(Valid:Ytn hp).
{ unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(Yae _ _ _ D)as Base.
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(YhRR start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay&OutF).
split.
- exact(YhRT input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower
D U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext Tables Catalog).
- destruct OutF as(_&_&_&ReadFields).
destruct(ReadFields 64 idx(or_intror(or_introl eq_refl)))as(_&_&Count).
unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory fin=memory last);exact Count.
Qed.
End Qc28.

Module Qc29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8 Qby QY9 Qavc QrN QrW Qgx Qa9 QJ Qac QbO QaS Qad Qbi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfP QaR.
Theorem YhRV {F}(en mark:state 64 F)bs pl rows n bo arr tx buf floor oldidx msg fence first owns:
code en=Yi ->reached body en QaD0.YoH mark ->
system_builder_geometry en bs tx arr buf floor ->
Y7 mark bs tx msg fence first owns ->
YeCN en pl rows n bs ->YFj en bo arr oldidx ->
(forall a,YgS pl bo a ->memory mark a=memory en a) ->
YeCN mark pl rows n bs/\Yn9 mark bo(w2n arr+128)[(56,arr);(64,oldidx)].
Proof.
intros C At[Buf Order K End Al High Floor]
(hp&old&fresh&warm&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bmark&_)
(Bs&P&PE&R&RE&Row&Count) (h&key&j&owner&tab&_&_&_&_&_&_&_&_&Out&_)Keep.
split.
- split;[exact Bmark|];repeat split;try assumption;unfold Yj;rewrite Keep by(unfold YgS;cbn[List.In];tauto);assumption.
- destruct Out as(Bo&Bound&_&Fields).
assert(Bname:FLOOKUP(globals mark)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ exact(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")Ynq body=true)At)). }
split;[now rewrite Bname|split;[exact Bound|split;[exists hp;split;[exact H|lia]|]]].
intros off v I;destruct(Fields off v I)as(Fit&Dom&Read);split;[exact Fit|split;[now rewrite(YbD _ _ _ _ At)|]].
unfold Yj;rewrite Keep;[exact Read|].
unfold YgS;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
Qed.
End Qc29.

Module Qc2A.
Import QjY Qcl Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo.
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Y4d,s)=(Some(panSem.Return ret),t) ->
exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y4d),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(Ye9 arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QBs Qv2.
Theorem YhRW input ctxt s0 k sys fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
exists mid mark after target,evaluate(Qc1.fresh_tx_call,sys)=(None,mid) /\
Ya sys(strlit "target")target/\Yl mark=Yl mid/\Ya mark(strlit "addr")target/\
evaluate(YdX 8 "addr",mark)=(None,after) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys(YmO(Yh guestFn_get_account_optional))after/\
exists result value,evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\Yd7X sys result fin target ret.
Proof.
intros D start At Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yae _ _ _ D)as Bs0.
change(evaluate(Seq Qc1.fresh_tx_call Y4d,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaD Qc1.fresh_tx_call _ _ _ _ eq_refl Run)as(mid&Fresh&Tail).
assert(R:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(YQ _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target&Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Yc1 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y4d),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y4d mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YJS _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcvF _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
assert(Done:Yd7W sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs1&b1&ls1&rt1&val1&end1&last1&A1&L1&E1&T1&Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as<-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as<- <-;change(evaluate(Yla,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(Yla,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as<-;now rewrite Close.
}
assert(Cont:Yd7X sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
exists mid,mark,after,target;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact AfterAt|exists result,value;auto]]]]]].
Qed.
End Qc2A.

Module Qc2B.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ QaRD QzI Qek Qve QaYI Qgb.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem YhRX input ctxt s0 k sys fin lower bo off ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->
exists st last rv target,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\Ya st(strlit "addr")target/\
memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w/\(exists owner tab stop,Ysn st owner tab stop/\w2n bo+88<=w2n owner/\w2n owner+72<=w2n tab/\YaJ(w2n stop)(globals st) /\Yo sys owner/\block_prefix_frame sys st owner) /\exists result,Yl result=Yl last/\Yd7X sys result fin target ret.
Proof.
intros D start At U P Cut Run Name Small;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YhRW input ctxt s0 k sys fin ret D At Run)
as(mid&mark&after&target&Fresh&Target&Frame&Addr&Mark&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)
as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))
as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvs _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))
by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Entry;exact Ts).
assert(Hp2:Yo second hp)by(change(Yo(Yl second)hp);rewrite Entry;exact H).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ycw3 start sys mid mark after second st target lower owner hp M(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Ts2 Hp2 U P Time)as(Old&Keep).
destruct(YdKI _ _ start sys lower system_after_record M(Yae _ _ _ D)U P At Time)as(b&h&G&Hp&BoLo&BoFit&Cap).
rewrite Name in G;injection G as<-;unfold Yo in Old;rewrite Old in Hp;injection Hp as<-.
assert(Sponge:112<=w2n YG)by(vm_compute;discriminate).
destruct(Keep ltac:(lia))as(_&_&_&Words).
assert(Pos:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;pose proof(w2n_lt owner);lia).
assert(Word:memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w)by(apply Words;lia).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc1 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct&limit&Row&Gap&Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yap(strlit "ts")setter_member(proj1(YcQz _(or_introl eq_refl))) (YdX 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YAq st owner ct limit code_row).
{ apply(YcaK second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold Yky;lia|change(Yan(Yl second)owner 8 src);rewrite Entry;exact Src|change(YHe(Yl second)frontier src 20 24);rewrite Entry;exact Live|change(YAq(Yl second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaJ(w2n limit)(globals st)).
{ apply(Ycvv(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target;split;[exact St|split;[exact Read|split;[lia|split;[exact AddrS|split;[exact Word|split]]]]].
- exists owner,ct,limit;split;[exact(conj TsS Rs)|split;[lia|split;[lia|exact(conj Credit(conj Old(Keep ltac:(lia))))]]].
- exists result;auto.
Qed.
End Qc2B.

Module Qc2C.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao QbN Qaj Qau Qaf Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qad ProtectedGlobal.
Import QEj Qby QcB QdI Qah Qbk Q5L Qam Qgx Ql3 QcG QcY Qdx Qeq QcU QahC Qaa Q2h Qcw.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YhRY(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional" \/f=strlit "memeq" \/f=strlit "htab_get")
|_=>false end.
Example lookup_workspace_sites:forallb(YaG YhRY QcG.writer_family)(functions guestAst)=true/\
YhRY after_block_read=true/\YhRY(Yh guestFn_get_code)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhRZ {F} p0(start sys en:state 64 F)lower bo:
YhRY p0=true ->
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start sys_body sys ->reached sys_body sys p0 en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
YjA(Yks(w2n bo+88))en/\w2n YG<=w2n bo/\
exists key buf,w2n key+64<=w2n bo/\w2n buf+64<=w2n bo/\forall p st,reached p0 en p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)YaH=Some(ValWord buf) /\
Yb4 st Yc8 Yc7 YG.
Proof.
intros Observe M B U P Root Visit Time Name;pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(T:lower<=clock sys)by(pose proof(YaE _ _ _ _ Visit);lia).
destruct(YR0 _ _ start sys lower system_after_record M B U P Root T)as(b&init&Bo&I&Hp&From).
rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Ynq sys_body=true)Visit)),Bo in Name;injection Name as Eq;subst b.
destruct(YdKI _ _ start sys lower system_after_record M B U P Root T)as(b&h&G&H&Front&Room&Cap).
rewrite Bo in G;injection G as Eq;subst b.
split;[refine(Yo9 YhRY sys_body sys en p0(w2n bo+88) (proj1 lookup_workspace_sites)C(proj2 ext_floor_checks)_ Visit Observe);exists h;auto|].
split;[exact Front|].
destruct(YdKL start init bo M B I Hp)as(key&KLow&K).
destruct(YdKK start init bo M B I Hp)as(buf&NLow&N).
exists key,buf;split;[exact KLow|split;[exact NLow|intros p st At]].
pose proof(Qaa.Yn _ _ _ _ _ _ From(Qaa.Yn _ _ _ _ _ _ Visit At))as Path.
exact(conj(K _ _ Path)(conj(N _ _ Path)(YdZF start init st Yas p M B eq_refl I Path))).
Qed.
End Qc2C.

Module Qc2D.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QbO QbE Qck QaT QaeJ QbH Qbv Qe0 Q64 Qdn Qa7 Qax QcP Qeq Qfh Qbi QAV Qbk Qdi Qko Qa6C QfX QaV Qbx Qbf Qbl QaM.
Example receipt_call_dominates_merge:
forallb(cut_entry YNY YIW(fun _=>true))(functions guestAst)=true/\
Ye7 YNY YIW(fun _=>true)QG.entry_call=true/\
Ye7 YNY YIW(fun _=>true)YdKk=false/\
YeZ YNY QG.entry_call=[YcS] /\
incoming_slot YIW(strlit "out")Yeu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst Yi Yeu YdKk Ybf.
Theorem YhRa {F}(start before:state 64 F):
code start=Yi ->reached QG.entry_call start YdKk before ->
exists site ls ret out,
let en:=set_locals ls(dec_clock site)in
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start YcS site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),ret) /\
reached QG.entry_call start Ybf en/\reached QG.entry_call start Yeu caller/\
reached Yeu caller YdKk before/\Ya before(strlit "out")out/\clock before<=clock ret.
Proof.
intros C At;destruct receipt_call_dominates_merge as(Closed&Root&Bad&Only&Slot).
destruct(Yfm _ _ _ Closed _ _ _ _ C Root Bad At)as(p&site&Tag&Seen&Path).
pose proof(Yc5 _ _ _ _ _ C Seen Tag)as In;rewrite Only in In;destruct In as[<-|[]].
pose proof(YP _ _ C _ _ Seen)as Cs.
destruct system_out_excludes_transaction as(Ex&_&Mark&_).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&caller&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|].
unfold YcS in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq _ _ Ex _ _ _ _ _ _ Cs H(eq_refl:YxL(strlit "process_message_call")=true))as No end.
pose proof(YaT _ _ Ex _ _ _ _(Yfb _ _ _ _ Cs Edge)No Tail);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as(vs&A&L&_)end.
unfold lookup_code in L;rewrite Cs,output_wrapper_decl in L;destruct(_&&_)%bool in L;[injection L as Body Loc Shape;subst|discriminate].
destruct(Ye9 val ltac:(congruence))as(out& ->).
pose proof(Yfb _ _ _ _ Cs Edge)as Cc.
pose proof(YTQ _ _ Ex _ receipt_spine_checked _ _ _ Cc Tail Mark)as Way.
pose proof(YazR _ _ _ _ _ _ Way Slot)as Name.
match goal with H:QJ.entry_call _ _ _ _ ?ls _,R:evaluate(_,_)=(Some(panSem.Return _),?ret) |- _=>exists site,ls,ret,out end;
cbn zeta;split;[exact Seen|split;[assumption|split;[assumption|split;[eapply reached_child;[exact Seen|eapply bound_run;eassumption]|]]]].
split;[eapply reached_child;eassumption|split;[exact Tail|split;[unfold Ya;rewrite Name;apply YaS|exact(YaE _ _ _ _ Tail)]]].
Qed.
End Qc2D.

Module Qc2E.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv Qc2D QFj Qco QfW Q64 Qdn QbC QOf QiB QQd Qdi QaY Qbx QbV Qbk QcG QbX3.
Definition YhRb(p:prog 64):=match p with
|DecCall _ _ f[] (Seq(Store _(Var Global g))_) =>bool_decide(f=strlit "te_new") &&bool_decide(g=strlit "vm_system_address")
|_=>false end.
Example system_environment_after_record:
forallb(cut_entry YhT YhRb Yu5)(functions guestAst)=true/\
Ye7 YhT YhRb Yu5 QG.entry_call=true/\
Ye7 YhT YhRb Yu5 Yla=false/\
forallb(YaG YhRb QcG.writer_family)(functions guestAst)=true/\
excludes_site YhRb QcG.writer_family Ytp=true/\
forallb(YaG YhRb YN9)(functions guestAst)=true/\excludes_site YhRb YN9 YpW=true/\
YhRb Yas=false/\YhRb(Seq YpW Yr4)=false/\YhRb Yla=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qc2E.

Module Qc2F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85.
Theorem YhRc {F}(s t:state 64 F)hp owner tab stop buf ret a:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ysn s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
w2n buf+52<=w2n a ->w2n a+8<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor AfterKey Older Run;pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun mg=>fst mg a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcaP _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcaR entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Wz)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Ysn u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.Qu0.YcaL u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Fr:=YcwM u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun mg=>fst mg a)All:memory t a=memory mid a).
rewrite(Fr a ltac:(left;lia));change(memory z a=memory s a);rewrite Wz by(right;lia).
exact(f_equal(fun mg=>fst mg a)Before).
Qed.
End Qc2F.

Module Qc2G.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo Qay QcU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QaYI.


Import QzI Qgb Qfj Qoh QaI QlS Qve Qno.
Definition YhRd {F}(en:state 64 F)bo owner tab:=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72(Yx r) /\
Yo en hp/\w2n hp<=w2n Yz/\Ybe en hp r/\Qas.table_stride r=24/\
forall base bytes,(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88) ->
88<=w2n base/\w2n base+bytes<=w2n hp/\let ar:=table_arrays_at r in
YnB base bytes(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcZ ar)(Qas.table_stride r).
Theorem YhRe {F}(en fin:state 64 F)bo off owner tab stop val:
mapped en ->Ysn en owner tab stop ->off+8<=72 ->YhRd en bo owner tab ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->
Ysn fin owner tab stop/\memory fin(bo+n2w off)%w=memory en(bo+n2w off)%w.
Proof.
intros M(Ts&Row)Small(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&Outside)Mark.
destruct(YoQ en fin bs(Yx r)val(proj1 M)Bs Slot Mark)as(u&z&rv&key&Entry&Exit&Addr&T&K&V&Call).
set(regions:=fun(base:word 64)(bytes:N)=>(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88)).
assert(Ranges:forall b n,regions b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n In;destruct(Outside b n In)as(Lo&Hi&_);unfold regions in In;intuition lia. }
assert(Cells:forall b n a,regions b n ->YB b n a ->memory fin a=memory en a).
{ intros b n a In Cell;destruct(Outside b n In)as(Lo&Hi&Apart).
change(memory(Yl fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybe u hp r).
{ destruct Ready as(Low&Width&Wide&Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Yly en u hp hp(Yx r) (Yau r) (Qas.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yl u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yo u hp)by(change(Yo(Yl u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Entry).
rewrite(Ykj u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call b n a Lo(proj1(proj2(Ranges b n In)))Hi Apart Cell).
change(memory(Yl u)a=memory en a);now rewrite Entry. }
split.
- split.
+rewrite(Yap(strlit "ts")setter_member(proj1(YcQz _(or_introl eq_refl))) (record_read,en) (proj1 M)eq_refl _ _ Mark);exact Ts.
+apply(YcR1 en fin owner tab stop(Build_record_table 40 52 56 8)hp regions(proj1(evaluate_invariants _ _ _ _ Mark))Row ltac:(change(48<=72);lia));unfold regions;intuition.
- assert(In:regions bo 72)by(unfold regions;auto).
destruct(Ranges _ _ In)as(_&_&Hi);apply(Cells bo 72 _ In);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc2G.

Module Qc2H.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo Qay QcU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QaYI.


Import QzI Qgb Qfj Qno Qc2G.
Definition YhRf {F}(en:state 64 F)target bo owner tab:=
exists block bs heap owns,
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72 block/\
YGN en heap block 20 24(YvH owns block 24) /\
(forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) /\
owns bo 72/\owns owner 72/\owns tab 88/\
(forall a,Ycy target 20 a ->exists base bytes,owns base bytes/\YB base bytes a) /\
w2n target+20<=dimword 64/\Yo en heap/\aligned 3 heap/\w2n heap<=w2n Yz/\sourceBase<=w2n block.

Definition YhRg {F}(en:state 64 F)target bo owner tab:=
(exists bs block frontier,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
Yan en bs 72 block/\Yzt en frontier block 20 24 YzV/\w2n frontier<=w2n bo) \/
(YhRf en target bo owner tab \/YhRd en bo owner tab).

Theorem YhRh input ctxt s0 k sys st last lower bo off target owner tab stop rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->
Ysn st owner tab stop ->Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->YhRg en target bo owner tab) ->
Ysn last owner tab stop/\memory last(bo+n2w off)%w=memory st(bo+n2w off)%w.
Proof.
intros D start Sys At U P Time Name Small Old Gap Credit Row Addr Run Physical.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(Yph _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)
as[Eq|(en&fin&before&done_&val&MarkAt&Entry&Key&Mark&Next&_&ReadAt&Read&Exit)].
- split;[change(Ysn(Yl last)owner tab stop)|change(memory(Yl last)(bo+n2w off)%w=memory st(bo+n2w off)%w)];now rewrite Eq.
- assert(Re:Ysn en owner tab stop)by(change(Ysn(Yl en)owner tab stop);now rewrite Entry).
pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof Credit as Floor0;destruct Floor0 as(h0&H0&Size0&Cap0).
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt h0);lia).
assert(Both:Ysn fin owner tab stop/\memory fin a=memory en a).
{ destruct(Physical en MarkAt Entry Key)as[(bs&block&frontier&Bs&Slot&Empty&Before)|Live].
- split.
+apply(YcRY en fin owner tab stop val Me Re);[|exact Mark].
exists bs,block,frontier;repeat first[exact Bs|exact Slot|exact Empty|split];try lia.
rewrite Yq by(pose proof(w2n_lt h0);lia);lia.
+destruct(YcPa en fin bs block frontier 20 24 val Me Bs Slot Empty Mark)as(_&_&Cells);apply Cells;lia.
- destruct Live as[Live|Reusable];[|exact(YhRe en fin bo off owner tab stop val Me Re Small Reusable Mark)].
destruct Live as(block&bs&heap&owns&Bs&Slot&Table&Range&Bo&Owner&Header&Query&FitK&Heap&Al&CapH&Low).
pose proof(YcR0 en fin bs block heap target val owns Me Bs Slot Key Table Range Query FitK Heap Al CapH Low Mark)as(_&Gl&Cells).
split.
+destruct Re as(Ts&Empty);split;[rewrite Gl by(left;reflexivity);exact Ts|].
exact(YcR1 en fin owner tab stop(Build_record_table 40 52 56 8)heap owns(proj1(evaluate_invariants _ _ _ _ Mark))Empty ltac:(change(48<=72);lia)Owner Header Range Cells).
+pose proof(Range _ _ Bo)as Span.
apply(Cells bo 72 a Bo);unfold YB;lia. }
destruct Both as(Rf&W).
assert(Ce:YaJ(w2n stop)(globals en))by(change(YaJ(w2n stop)(globals(Yl en)));now rewrite Entry).
pose proof(Ycvv(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaJ(w2n stop)(globals before))by(change(YaJ(w2n stop)(globals(Yl before)));now rewrite Next).
destruct Cb as(hp&H&Bound&Cap).
assert(Rb:Ysn before owner tab stop)by(change(Ysn(Yl before)owner tab stop);now rewrite Next).
pose proof(Qaa.Yn _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaO _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")Ynq body=true)Here));exact Name).
destruct(YhRZ after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yae _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)
as(_&Front&buf&nib&Klo&Nlo&Live).
split.
+change(Ysn(Yl last)owner tab stop);rewrite Exit;change(Ysn done_ owner tab stop).
exact(Ycx0 input ctxt s0 k before done_ hp nib owner tab stop lower rv D
(Qaa.Yn _ _ _ _ _ _ Sys Here)Rb H Cap ltac:(lia)ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
+pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D(Qaa.Yn _ _ _ _ _ _ Sys Here)H Cap ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a).
rewrite(YjQ before done_ a rv(YP _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a);rewrite W.
change(memory(Yl en)a=memory st a);now rewrite Entry.
Qed.
End Qc2H.

Module Qc2I.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo Qay QcU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qc2F QLu.


Import Qc2H.
Definition YhRi {F}(sys:state 64 F)lower bo:=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->Ya st(strlit "addr")target ->Ysn st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->
Yo sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->YhRg en target bo owner tab.
End Qc2I.

Module Qc2J.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QHj Qau Qaj Qaf QaV Q1w.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QaZC Qgg Qj0 QQl Q7D QcE QkZ Q4K Q73 QaNj QaZD QaYF QF0 Qa9 Qah Qnd QaYW QaZE QMB Qaq.
Theorem YhRj(checked:bool)input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Ycyw checked)sys ->
reached(Ycyw checked)sys block_lookup_tail st ->
Ya sys(strlit "target")key ->Ya st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yx4 st cap bs tab owns ->w2n cap+24<=w2n hp ->
Yo st hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
forall base bytes a,owns base bytes ->YB base bytes a ->w2n bs<=w2n a ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds base bytes a Member Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Site)as Ms.
destruct(Yph block_lookup_tail st st t key rv(reached_root _ _) (proj1 Ms)Key Run)as[Frame|(en&fin&before&last&v&At&Frame&KeyE&Mark&Next&_&After&End&Exit)].
- change(memory(Yl t)a=memory(Yl st)a);rewrite Frame;reflexivity.
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact Ms).
assert(Re:Yx4 en cap bs tab owns)by(change(Yx4(Yl en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs&Slot&Low&Gap&Fit&_).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(Ycx1 input ctxt s0 k sys key D Root Target)|exact(Y7h input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner&Bo&Older).
pose proof(Yn _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")Ydj(Ycyw checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 Qnd.block_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ Root)C MarkSite)),Bo in Bs;injection Bs as<-.
destruct(YcTN en fin hp owner tab key v owns Me(Ycvo en cap hp owner tab owns Re ltac:(lia))He Al Hi Bounds KeyE(YcTG en hp tab key ltac:(lia)ltac:(lia))Mark)as(markhp&Hm&Am&Span&Rm).
destruct(Bounds base bytes Member)as(Lo&Min&Top).
pose proof(Ycvp en fin cap owner tab hp v owns Me Re ltac:(lia)He Hi Mark base bytes Member Lo Min Top a Cell)as KeepMark.
assert(Rb:Yx4 before markhp owner tab owns)by(change(Yx4(Yl before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:Yo before markhp)by(change(Yo(Yl before)markhp);rewrite Next;exact Hm).
pose proof(YaO _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(Ycx3 input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcTM _ _ _ _ _ Rb)U P End ltac:(lia))|exact(Ycyv input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcTM _ _ _ _ _ Rb)U P End ltac:(lia))]):exists stop,Yo last stop/\ w2n markhp<=w2n stop<=w2n Yz/\YED last stop owner tab/\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop&H&Lim&L&Ts&Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
assert(Rl:Yx4 last markhp owner tab owns)by(apply(YcTS before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
change(memory(Yl t)a=memory(Yl st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by(unfold YB in Cell;lia).
change(memory(Yl before)a=memory en a);rewrite Next;exact KeepMark.
Qed.
End Qc2J.

Module Qc2K.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U Qb0P QaYN QaNj QkZ Q4K QMB QZ QaYZ QaYK QaZE QaNR Qc2J Qaq QjY QY.
Theorem YhRk input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcRG(Yh guestFn_process_checked_system_transaction)sys YY5 wrapper ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock wrapper ->
exists lookup codefin cv ready owner addr ct ce cur,
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys/\
reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup/\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_checked_system_transaction)sys YRt ready/\
follows_route YcwE YRt ready YY5 wrapper/\Yl ready=Yl codefin/\
Yo sys owner/\clock wrapper<=clock sys/\
forall bs tab prior,Yx4 sys owner bs tab prior ->
(forall b n,prior b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n owner) ->
exists next,Yo lookup next/\w2n cur<=w2n next<=w2n Yz/\
Ysn lookup owner ct ce/\YPL lookup owner addr cur ct ce/\
Yx4 lookup next bs tab(YcwK prior owner cur) /\
forall b n a,prior b n ->YB b n a ->w2n bs<=w2n a ->memory lookup a=memory sys a.
Proof.
intros D start Site Path U P Cut.
destruct(YcxA input ctxt s0 k sys wrapper lower D Site Path U P Cut)as(st&fin&rv&lookup&codefin&cv&ready&target&owner&addr&ct&ce&cur&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&SysTarget&Target&Base&SysTime&Cr&Ar&FinFrame&Prefix&Carry&Slice&AM).
exists lookup,codefin,cv,ready,owner,addr,ct,ce,cur;do 8(split;[assumption|]).
intros bs tab prior Rows Bounds.
pose proof Rows as(_&_&Low&Gap&Fit&_).
assert(Floor:112<=w2n owner)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
set(owns:=YcwK prior owner cur).
pose proof(Ycw2 sys st owner owner bs tab owns(Prefix Floor)(N.le_refl _)(YcwL sys owner cur bs tab prior Rows))as St.
pose proof Ar as(_&_&O&T&CE&Limit&_).
assert(Sizes:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n cur).
{ intros b n[Old|(H&S&_&E)];[destruct(Bounds b n Old)as(H&S&E)|];repeat split;lia. }
destruct(Ycyx true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia)U P St ltac:(lia)Ptr Al Hi Sizes)as(h&H&Lim&RowsF&Ts&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Af:YPL fin owner addr cur ct ce)by(apply(YcwG st fin owner addr cur ct ce Ar Ts Dom Byte);intros;apply Keep;lia).
assert(Cf:Ysn fin owner ct ce).
{ apply(YcaO st fin owner ct ce Cr Ts Dom);unfold Yj;intros;apply Keep;rewrite Yq by(pose proof(w2n_lt cur);lia);lia. }
destruct(AM h H Lim Af)as(next&Np&More&An).
destruct(Slice h h bs tab H(proj2 Lim)(N.le_refl _)(YcTM _ _ _ _ _ RowsF))as(other&Ho&_&Bl).
destruct(FinFrame h H(proj2 Lim))as(Dl&El&Ml).
exists next;split;[exact Np|split;[lia|split;[exact(Carry Cf)|split;[exact An|]]]].
split.
- apply(Ycvo lookup h next bs tab owns);[|lia].
apply(YcTS fin lookup h bs tab owns RowsF);[rewrite(proj1 Bl),(proj1 RowsF);reflexivity|exact Dl|exact El|intros;apply Ml;lia].
- intros b n a Member Cell Above;destruct(Bounds b n Member)as(Blo&Bsz&Bend).
pose proof(YhRj true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia)U P St ltac:(lia)Ptr Al Hi Sizes b n a(or_introl Member)Cell Above)as W.
rewrite Ml by(unfold YB in Cell;lia);rewrite W;destruct(Prefix Floor)as(_&_&_&Words);apply Words;unfold YB in Cell;lia.
Qed.
End Qc2K.

Module Qc2L.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qev Qdq Qac Q2G QkZ QaNj QrW Qca Qaz Qf3 QaZF Qd6 Qou QaZH.
Definition YhRl {F}(s:state 64 F)bo arr idx:=YIH s bo arr idx/\
forall buf bs,FLOOKUP(globals s)sk_key=Some(ValWord buf) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n bs<=w2n bo/\w2n buf+64<=w2n bo.
End Qc2L.

Module Qc2M.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY QaYN QbC QkZ Q85 QaNj QP4 QaYO QMt QaYX QaYK QaYZ QaNR Q2G QaYE Qq4 QaYa Qc2K Qc2F Qc2L Qou Qd6 Qg9 Qf3 QaZH QY Qaq QZ.
Theorem YhRm input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
follows_route YcRG(Yh guestFn_process_checked_system_transaction)sys YY5 wrapper ->
lower<=clock wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhRl sys bo arr idx ->
exists ready hp,reached(Yh guestFn_process_checked_system_transaction)sys YRt ready/\
follows_route YcwE YRt ready YY5 wrapper/\
YhRl ready bo arr idx/\Yo ready hp/\w2n hp<=w2n Yz.
Proof.
intros D start Root Path Cut U P((base&buf&bs&tab&Hb&K&Low&OutGap&Fields&Rows) &Ordered).
pose proof(Ordered buf bs K(proj1 Rows))as(Below&Away).
destruct(YhRk input ctxt s0 k sys wrapper lower D Root Path U P Cut)as(lookup&fin&cv&ready&owner&addr&ct&ce&cur&_&Look&Code&Visit&Route&Frame&Base&Time&Input).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ycx4 start sys M(Yae _ _ _ D)Root)as(key&actual&Ptr&Gap&Stable).
unfold Yo in Ptr,Hb,Base;rewrite Base in Ptr,Hb;injection Ptr as<-;injection Hb as<-.
pose proof(Stable _ _(reached_root _ _))as Sk;rewrite K in Sk;injection Sk as<-.
set(prior:=YKd buf bo arr)in*.
destruct Fields as(Bo&Ends& (hp0&Ptr0&Fit&High) &Cells).
rewrite Base in Ptr0;injection Ptr0 as<-.
assert(Bounds:forall b n,prior b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n owner)by(intros b n[[-> ->]|[[-> ->]|[-> ->]]];repeat split;lia).
destruct(Input bs tab prior Rows Bounds)as(next&Pn&Room&Cr&Ar&Bl&Old).
pose proof Ar as(_&_&O&T&CEnd&Limit&_).
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Look).
pose proof(Stable _ _ Look)as Key.
destruct(Ycvz lookup fin next owner ct ce buf cv Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)Code)as(Post&_).
set(owns:=YcwK prior owner cur).
assert(Tab:owns ct(w2n ce-w2n ct))by(right;unfold YcTR;repeat split;lia).
pose proof(YcwP lookup fin next owner ct ce buf cv bs tab owns Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)Bl(or_introl(or_introl(conj eq_refl eq_refl)):owns buf 64)Tab Code)as Done.
assert(Hr:Yo ready next)by(change(Yo(Yl ready)next);rewrite Frame;exact Post).
exists ready,next;split;[exact Visit|split;[exact Route|split;[|exact(conj Hr(proj2 Room))]]].
assert(Br:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 QaZH.output_tail_keeps_record)_ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")YcxT(Yh guestFn_process_checked_system_transaction)=true)Visit));exact Bo. }
assert(RowsR:Yx4 ready next bs tab prior).
{ change(Yx4(Yl ready)next bs tab prior);rewrite Frame.
apply(YcxB fin next bs tab owns prior);[intros;now left|exact Done]. }
pose proof(Stable _ _ Visit)as Sk.
split;[|intros buf' bs' K' B';rewrite Sk in K';injection K' as<-;rewrite(proj1 RowsR)in B';injection B' as<-;auto].
exists next,buf,bs,tab;split;[exact Hr|split;[exact Sk|split;[exact Low|split;[exact OutGap|split;[|exact RowsR]]]]].
split;[exact Br|split;[exact Ends|split;[exists next;split;[exact Hr|lia]|]]].
intros off value Member;pose proof(Cells off value Member)as(Sz&Dom&W);split;[exact Sz|split].
- rewrite(proj2(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Visit)),<-(proj2(path_mapped _ _ _ _ M Root));exact Dom.
- assert(Off:off=56 \/off=64)by(destruct Member as[E|[E|[]]];apply(f_equal fst)in E;cbn in E;auto).
assert(Addr:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;pose proof(w2n_lt owner);lia).
change(memory(Yl ready)(bo+n2w off)%w=Word value);rewrite Frame.
change(memory fin(bo+n2w off)%w=Word value).
rewrite(YhRc lookup fin next owner ct ce buf cv(bo+n2w off)%w Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)ltac:(lia)ltac:(lia)Code).
rewrite(Old bo 72(bo+n2w off)%w(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(unfold YB;lia)ltac:(lia));exact W.
Qed.
End Qc2M.

Module Qc2N.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0 QaZ7 QaS2 QaB QZ Qq4 Q4K QMB QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QH8 Qd6 QaNj QY.
Lemma YhRn {F}(s fin:state 64 F)bo arr idx rv:
code s=Yi ->Ya s(strlit "n")(n2w 8) ->YIH s bo arr idx ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),fin) ->
YIH fin bo arr idx.
Proof.
intros C N(hp&buf&bs&tab&H&Sk&Low&Gap& (B&BoEnd& (base&Q&Fits&Hi) &Fields) &Rows)Run.
unfold Yo in H;rewrite H in Q;injection Q as<-.
destruct(YdT _ _ _ _ C N Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-;set(stop:=Yab hp(n2w 8))in*.
specialize(Grow Hi);destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,buf,bs,tab;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split]].
+exists stop;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
+intros off value V;destruct(Fields _ _ V)as(Size&D&W);split;[exact Size|split;[rewrite Dom;exact D|unfold Yj in*;now rewrite Mem]].
- apply(Ycvo fin hp stop bs tab _);[|lia].
apply(YcTS s fin hp bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem].
Qed.
End Qc2N.

Module Qc2O.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE QPl Qc1 QaM Qai QaV QMB QaYa QaYK QaNR Q2G Qq4 Q4U QaYX QkZ Q4K QaYb Qc2M Qc2L Qou Qc2N QH8.
Theorem YhRo input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
follows_route YcRG(Yh guestFn_process_checked_system_transaction)sys YY5 wrapper ->
lower<=clock wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhRl sys bo arr idx ->YIH wrapper bo arr idx.
Proof.
intros D start Root Path Cut U P Tab.
destruct(YhRm input ctxt s0 k sys wrapper lower bo arr idx D Root Path Cut U P Tab)as(ready&hp&At&Route&St&H&Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1(path_mapped _ _ _ _ M Root))_ _ At)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq YcxC YcxD)ready YcxD mid)in Step;inversion Step;subst.
match goal with H:evaluate(YcxC,_)=(None,_) |- _=>apply YcxE in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YRv)ready YRv wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;
assert(Se:YIH en bo arr idx)by(exact(Ye8F ready en bo arr idx eq_refl eq_refl eq_refl eq_refl(proj1 St)));
pose proof(YhRn en fin bo arr idx rv C eq_refl Se Run)as Last;
exact(Ye8F fin _ bo arr idx eq_refl eq_refl eq_refl eq_refl Last)end.
Qed.
End Qc2O.

Module Qc2P.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbg Qag Qbw QdP Qao Qbq Qbu QbX Qab Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qi2 Qbv Qam Qgx Qak Qgs Qah QdN Qdu QcS Qa6 QLm QZ0 QAv Qc2D QFj Qco QfW Q64 Qdn QbC QOf QiB QQd Qdi QaY Qbx QbV Qbk QcG QbX3 QeJ Qn4 Qfd QaV Qc2E Qb2K Qtf Qbo QaB Qe6 Qbr Qc23 QbO QaD0 Qac Qay QHA Qpx Qi1 QE8.

Import Qaa.

 
Theorem YhRp {F}(start sys w t:state 64 F)lower(req a msg:word 64)rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->w2n a+8<=w2n req ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe w ->YaJ(w2n req)(globals w) ->Ya w(strlit "m")msg ->
evaluate(Yhe,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,Yl en=Yl w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf en ->reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached Ybf en p st ->YN p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
(forall en z out,Yl en=Yl w ->forall u v,reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->w2n req<=w2n out ->evaluate(Ybo,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a) ->
memory t a=memory w a.
Proof.
intros M B U P Small Sys RootL Name Msg Run Time Wrapper Merge.
pose proof(Yn _ _ _ _ _ _ Sys RootL)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
change(reached QG.entry_call start YbfG w)in Root.
change(reached(Yh guestFn_process_unchecked_system_transaction)sys YbfG w)in RootL.
change(evaluate(YbfG,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:YbfG=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfF)by(vm_compute;reflexivity).
pose proof(YH7 start w msg lower M B Root U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Msg)as(ptr&Good&Region&Field).
rewrite Binding in Root,RootL,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ RootL Run)as(vs&body&ls&rt&val&z&last&Args&Look&En&Call&Post&Tail&Frame&Clock).
destruct route_callers as(_&_&_&_&Fn&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Arg:Ya(set_locals ls(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look];reflexivity. }
set(en:=set_locals ls(dec_clock w))in*.
destruct(YAJ en z val C Call)as(out& -> &Heap&Room).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in*.
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Suffix).
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Here:reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite system_incorporate_shape in Suffix.
destruct(YaD Ybo _ _ _ _ eq_refl Suffix)as(v&Inc&Mark).
assert(AtMark:reached(Yh guestFn_process_unchecked_system_transaction)sys YoH v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct Name as(h&H&Rm&Cap).
change(Yo w out)in Heap;unfold Yo in Heap;rewrite H in Heap;injection Heap as ->.
assert(O:Ya u(strlit "out")out)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:Ya v(strlit "out")out).
{ destruct(YbC _ _ _ _ _ Inc Logic.I)as(x&q&l&sh&value&end_&_&_&_&_& ->);exact O. }
assert(Older:w2n a+8<=w2n out).
{ lia. }
pose proof(YhRM start v last lower out _ rv M B U P(Yn _ _ _ _ _ _ Sys AtMark)Ov Older ltac:(lia)Mark)as Clean.
change(memory t a=memory w a).
rewrite(f_equal(fun s=>memory s a)Frame:memory t a=memory last a),Clean.
rewrite(Merge en z out eq_refl u v(Yn _ _ _ _ _ _ Sys En)Call Here eq_refl eq_refl eq_refl O Rm Inc ltac:(lia)).
apply(YePs en z out a msg ptr(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys En))Arg Region Field Good Call Older).
- specialize(Room ltac:(change(w2n out<=w2n Yz)in Cap;change(w2n out<=w2n Yz);exact Cap));change(w2n out+96<=18446744073709551616);unfold scratchStart in Room;lia.
- exact(Wrapper en z out eq_refl En(Yn _ _ _ _ _ _ Sys En)Call Tz Rm).
Qed.
End Qc2P.

Module Qc2Q.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qac Qaz Qas Qca QeR Qes Qf3 QaC QFL.

Import Qbs Qfe Qcr Qfx QaI Qbb Qey Qd2 Qar Qdw Qdq Qev Qde Qcn Qai QUT Qoh Qaq Qa5 QaO.
Import alignment.
Import QIk QFL.


Import QaY6.


Import Qdn Qjw QbO QaD0 QeJ Qbv QE8 Qc2E QQd QOf QbX3 Qaz QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo QcU QaYI QzI Qgb Qfj Qoh QlS Qve Qno Qc2G Qbj Qio Qb0U QbG QaA QaNR Qc2O Qou Qc2L QaI Qfi QaZH QrW Qc2F QLu Qc2H Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai Qc2I Qcf.

Import Qc2P.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem YhRq input ctxt s0 k sys ready last lower bo(a:word 64)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys Yla ready ->
evaluate(Yla,ready)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo) ->w2n a+8<=w2n bo+72 ->
(forall w,reached body sys Yhe w ->
(forall en z out,Yl en=Yl w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf en ->reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached Ybf en p st ->YN p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,Yl en=Yl w ->forall u v,reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
reached body sys Yfc u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(Ybo,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a)) ->
memory last a=memory ready a.
Proof.
intros D start Pr Sv Sys R Tail Tlast Name Small Cbs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
pose proof(evaluate_clock _ _ _ _ Tail)as Tready.
pose proof(Yn _ _ _ _ _ _ Sys R)as Root.
destruct(YdK7 YhRb Yla start ready lower system_environment_after_record M B Pr Sv Root ltac:(lia))
as(b0&h&Hb&H&Gap&Hi);rewrite Name in Hb;injection Hb as<-.
destruct(Yd7g YF9 Yla Yhe ready last rv returning_system_constructor_path Tail)
as(w&finish&Way&Eval&Memory&Time).
destruct(Y0T sys ready w h(path_mapped _ _ _ _ M Sys)(path_mapped _ _ _ _ M Root)H Hi R Way)
as(msg&Msg&Low&Alloc&Earlier).
pose proof(Yn _ _ _ _ _ _ R(YdO _ _ _ _ _ Way))as W.
assert(Safe:w2n a+8<=w2n h)by(pose proof(w2n_lt h);lia).
rewrite(f_equal(@memory _ _)Memory:memory last=memory finish).
transitivity(memory w a);[|exact(Earlier a Safe)].
destruct(Cbs w W)as(Pm&Inc).
apply(YhRp start sys w finish lower msg a msg rv M B Pr Sv ltac:(lia)Sys W Alloc Msg Eval ltac:(lia)).
- intros en z out Same Actual Visit Call Cut Older;exact(Pm en z out Same Actual Visit Call Cut msg ltac:(lia)Older).
- intros en z out Same u v Visit Call Here Mem G Cl Out Older Inc0 Cut;exact(Inc en z out Same u v Visit Call Here Mem G Cl Out msg ltac:(lia)Older Inc0 Cut).
Qed.
End Qc2Q.

Module Qc2R.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YhRr {F} ds p:=forall(s sys:state 64 F),mapped s ->reached p s sysbody sys ->
exists w,follows_route ds p s YRv w/\reached YRv w sysbody sys.
Lemma YhRs {F}:@YhRr F[]YRv.
Proof. intros s sys M R;exists s;exact(conj(conj eq_refl eq_refl)R). Qed.
Lemma YhRt {F}ds p q:Seq p q<>sysbody ->excludes_site YHr YUQ p=true ->
@YhRr F ds q ->@YhRr F(seq_second::ds)(Seq p q).
Proof.
intros Diff No Next s sys M R;destruct(YcxF s sys p q Diff No M R)as(u&Run&Rest&At).
destruct(Next u sys(path_mapped _ _ _ _ M At)Rest)as(w&Way&Last).
exists w;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Run|exact Way]]|exact Last].
Qed.
Lemma YhRu {F}ds name sh f args q:YUQ f=true ->
@YhRr F ds q ->@YhRr F(binding_tail::ds)(DecCall name sh f args q).
Proof.
intros Allowed Next s sys M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq YHr YUQ(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)p(set_locals ls(dec_clock s))_ _(proj1 M)No Rest)as Bad;discriminate Bad.
- lazymatch type of Rest with reached ?body ?st _ _=>destruct(Next st sys(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E))Rest)as(w&Way&Last);
exists w;split;[exists body,st;exact(conj eq_refl(conj E Way))|exact Last]end.
Qed.
Lemma YhRv {F}:@YhRr F YcRG checked_body.
Proof.
apply YhRt;[discriminate|reflexivity|].
apply YhRu;[reflexivity|].
apply YhRt;[discriminate|reflexivity|].
apply YhRu;[reflexivity|apply YhRs].
Qed.
Definition YhRw:=match YRv with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qc2R.

Module Qc2S.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcK QaD Q0c Qc2R.
Definition YhRx {F} ds p:=forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists w z,follows_route ds p s YRv w/\evaluate(YRv,w)=(Some(panSem.Return v),z) /\
Yl t=Yl z/\clock t=clock z.
Lemma YhRy {F}:@YhRx F[]YRv.
Proof. intros s t v Run;exists s,t;exact(conj(conj eq_refl eq_refl)(conj Run(conj eq_refl eq_refl))). Qed.
Lemma YhRz {F} p q ds:falls_through p=true ->@YhRx F ds q ->
@YhRx F(seq_second::ds)(Seq p q).
Proof.
intros Fall IH s t v Run;destruct(YaD p q s t v Fall Run)as(u&Pre&Next).
destruct(IH _ _ _ Next)as(w&z&Way&Out&Frame&Credit).
exists w,z;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Way]]|auto].
Qed.
Lemma YhS0 {F} k sh f args q ds:@YhRx F ds q ->
@YhRx F(binding_tail::ds)(DecCall k sh f args q).
Proof.
intros IH s t v Run;destruct(YcHt k sh f args q s t v Run)as(u&last&E&Tail& ->).
destruct(IH _ _ _ Tail)as(w&z&Way&Out&Frame&Credit).
exists w,z;split;[exists q,u;exact(conj eq_refl(conj E Way))|exact(conj Out(conj Frame Credit))].
Qed.
Lemma YhS1 {F} g eid arg q(s t:state 64 F)v:
evaluate(Seq(If g(Raise eid arg)Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(If g(Raise eid arg)Skip,s)=(None,s) /\ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s arg);try discriminate;destruct(_&&_)%bool;discriminate.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];auto.
Qed.
Lemma YhS2 {F}g eid arg q ds:@YhRx F ds q ->
@YhRx F(seq_second::ds)(Seq(If g(Raise eid arg)Skip)q).
Proof.
intros IH s t v Run;destruct(YhS1 _ _ _ _ _ _ _ Run)as(G&Tail).
destruct(IH _ _ _ Tail)as(w&z&Way&Body&Fr&Time);exists w,z;split;[exists q,s;split;[reflexivity|split;[apply seq_right_run;exact G|exact Way]]|auto].
Qed.
Lemma YhS3 {F}:@YhRx F YcRG checked_body.
Proof.
apply YhRz;[reflexivity|apply YhS0].
apply YhS2,YhS0,YhRy.
Qed.
End Qc2S.

Module Qc2T.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcK QaD Q0c Qc2R Qc2S Qc2L Qou QaZH Qg9 QrW Qd6.
Lemma YhS4 {F}(start s t:state 64 F)lower v:
mapped start ->reached QG.entry_call start YRv s ->
evaluate(YRv,s)=(Some(panSem.Return v),t) ->lower<=clock t ->exists en,reached YRv s sysbody en/\lower<=clock en.
Proof.
intros M At Run Cut;pose proof(path_mapped _ _ _ _ M At)as Ms.
change YRv with(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]YhRw:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(YhRw,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YhRw,cont))as[o last]eqn:Post;injection Run as -> <-.
assert(Active:reached QG.entry_call start sysbody en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]).
destruct(YhS1 _ _ _(panLang.Return(Var Local(strlit "out")))cont last v Post)as(_&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
change(lower<=clock z)in Cut.
exists en;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|pose proof(evaluate_clock _ _ _ _ Body);lia].
Qed.
Lemma YhS5 input ctxt s0 k entry w z v bo arr idx lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start checked_body entry ->follows_route YcRG checked_body entry YRv w ->
evaluate(YRv,w)=(Some(panSem.Return v),z) ->lower<=clock z ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YIH entry bo arr idx ->YhRl entry bo arr idx.
Proof.
intros D start Site Way Run Cut U P State;split;[exact State|intros buf bs Key Bs].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YdO _ _ _ _ _ Way)as W.
destruct(YhS4 start w z lower v M(Yn _ _ _ _ _ _ Site W)Run Cut)as(en&At&Time).
pose proof(Yn _ _ _ _ _ _ W At)as Path.
destruct(Ycz5 input ctxt s0 k en lower D(Yn _ _ _ _ _ _ Site Path)Time U P)as(key&b&blk&Sk&Bg&Order&Bl&Low).
destruct State as(hp&k0&bs0&tab&H&K0&L&Gap&Fields&Rows).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
rewrite(proj2(Yak _ _(proj1 output_tail_keeps_record)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YcxT checked_body=true)Path)),(proj1 Fields)in Bg;injection Bg as<-.
destruct initialized_tail_checked as(_&_&_&_&_&Keys&_).
rewrite(proj2(Yak _ _ Keys _ _ _ _ C(eq_refl:keeps_key sk_key Ydj checked_body=true)Path)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yak _ _(proj1 QrW.block_pointer_after_init)_ _ _ _ C(eq_refl:keeps_key(strlit "bs")Ydj checked_body=true)Path)),Bs in Bl;injection Bl as<-;auto.
Qed.
End Qc2T.

Module Qc2U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I Qdw Qb5 Qag QcD Qch Qev Qdq Qac.

Import QaNR QaM.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YhS6(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition YhS7:=List.hd panLang.Skip(YeZ YhS6 checked_body).








Lemma YhS8 {F}(u sys:state 64 F):
code u=Yi ->reached YhS7 u sysbody sys ->Yl sys=Yl u.
Proof.
intros Cu Path.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
set(tail:=match YhS7 with DecCall _ _ _ _ q=>q|_=>Skip end).
change(reached(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")
[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]tail)u sysbody sys)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst q.
pose proof(YcvH(set_locals ls(dec_clock u))sys Cu Rest)as<-;reflexivity.
- exfalso;pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Yfb _ _ _ _ Cu Edge) (eq_refl:excludes_site YHr YUQ tail=true)Rest)as Bad;discriminate Bad.
Qed.
End Qc2U.

Module Qc2V.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE QPl Qc1 QaM Qai QaV QMB QaYa QaYK QaNR Q2G Qq4 Q4U QaYX QkZ Q4K QaYb Qcc Qdf Qcr Qc2U Qc2R.
Local Abbreviation catalog:=YbP.






Import Qn4 QaYK QaY Qc2U Qc2R.
Import extra.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition YRu {F}(s e:state 64 F):=exists mid ls rt,
evaluate(Qc1.fresh_tx_call,s)=(None,mid) /\
QJ.entry_call mid(strlit "ext_code_of") [Var Local(strlit "target")]ext ls rt/\
e=set_locals ls(dec_clock mid).
End Qc2V.

Module Qc2W.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0 QaZ7 QaS2 QaB QZ Qq4 Q4K QMB QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou Qd6 QH8.
Definition Yvg {F}(s:state 64 F)bo arr cap:=exists idx,w2n idx<=cap/\ YIH s bo arr idx.
Lemma YhS9 {F}(s t:state 64 F)bo arr cap g args:
let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->cap<8 ->Yvg s bo arr cap ->evaluate(If g call Skip,s)=(None,t) ->
Yvg t bo arr(cap+1).
Proof.
intros call M Cap(idx&Bound&Rows)Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exists idx;split;[lia|exact Rows]].
unfold call in Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ye8F s en bo arr idx eq_refl eq_refl eq_refl eq_refl Rows)as Before.
pose proof(Ye8G en z bo arr idx rv M Before ltac:(lia)Body)as After.
exists(idx+n2w 1)%w;split;[|exact(Ye8F z _ _ _ _ eq_refl eq_refl eq_refl eq_refl After)].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qc2W.

Module Qc2X.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import Qc2W QH8.
Section CountedPath.
Context {F}(start:state 64 F)(lower:N)(bo arr:word 64).
Local Abbreviation root:=QG.entry_call.
Definition YhSA cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
lower<=clock t ->Yvg s bo arr cap ->Yvg t bo arr next.
Definition YhSB(post:state 64 F->Prop)cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->
Yvg s bo arr cap ->post sys.
Definition counted_path:=YhSB Ycvm.
Lemma counted_same(s t:state 64 F)cap:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Yvg s bo arr cap ->Yvg t bo arr cap.
Proof. intros W G D B(i&Small&Out);exists i;split;[exact Small|exact(Ye8F s t _ _ _ W G D B Out)]. Qed.
Hypothesis M:mapped start.
Lemma YhSC(post:state 64 F->Prop)cap next p q:Seq p q<>sysbody ->excludes_site YHr YUQ p=true ->
YhSA cap next p ->YhSB post next q ->YhSB post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(YcxF s sys p q Diff No(path_mapped _ _ _ _ M At)R)as(mid&Run&Sub&Next).
apply(Tail _ _(Yn _ _ _ _ _ _ At Next)Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(YaE _ _ _ _ Sub);lia|exact T].
Qed.






Lemma counted_seq cap next p q:Seq p q<>sysbody ->excludes_site YHr YUQ p=true ->
YhSA cap next p ->counted_path next q ->counted_path cap(Seq p q).
Proof. exact(YhSC Ycvm cap next p q). Qed.






End CountedPath.
End Qc2X.

Module Qc2Y.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNy QaO1 Qae Qad Qa0 QaZ7 QaS2 Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition YhSD:exp 64:=Op asm.Add[Panop Mul[var "dep_cap";Const(n2w 2)];Const(n2w 1024)].
Definition YhSE:prog 64:=Seq(copy_call(var "nd")(var "dep")(var "dep_n"))
(Seq(Assign Local(strlit "dep")(var "nd"))(Assign Local(strlit "dep_cap")YhSD)).
Definition YhSF:=DecCall(strlit "nd")One(strlit "alloc")[YhSD]YhSE.
Definition YhSG {F}(root s:state 64 F)floor:=exists base used cap hp,
Ya s(strlit "dep")base/\Ya s(strlit "dep_n")used/\Ya s(strlit "dep_cap")cap/\
deposit_buffer_bounds floor base used cap hp/\Yd4R root s floor hp/\w2n(YczV used)<=w2n cap.
Lemma YhSH {F}(s:state 64 F)cap:Ya s(strlit "dep_cap")cap ->
eval s YhSD=Some(ValWord(YczW cap)).
Proof. intro C;unfold YhSD;cbn[eval extra.OPT_MMAP];unfold Ya in C;rewrite C;
change(Some(ValWord((cap*n2w 2)+(n2w 1024+n2w 0))%w)=Some(ValWord(YczW cap)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YhSI {F}(s t:state 64 F)key e v:
eval s e=Some v ->evaluate(Assign Local key e,s)=(None,t) ->t=set_var key v s.
Proof. intros V R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(is_valid_value _ _ _ _)in R;[injection R as<-;reflexivity|discriminate R]. Qed.
Theorem YhSJ {F}(root s t:state 64 F)floor:mapped s ->Yd4S root s floor ->
evaluate(YhSF,s)=(None,t) ->YhSG root t floor.
Proof.
intros M(base&used&cap&hp&D&N&C&Bounds&Frame)Run.
pose proof Frame as(G&Words);assert(H:Yo s hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YcUj s t _ _ _ _ hp M H(deposit_heap_bounded _ _ _ _ _ Bounds)(YhSH s cap C)Run)
as(b&fin&Mb&L&Mem&Ptr&Grow&Hi&Tail&_&_&Gb& ->).
set(size:=YczW cap)in*;set(next:=Yab hp size)in*.
destruct(YczY _ _ _ _ _ next Bounds Grow Hi)as(Grown&Enough).
pose proof(Yd4U root s b floor hp next Frame Gb Mem)as Fb.
destruct(Ya4 _ _ _ _ Tail)as(u&Copy&Rest);destruct(Ya4 _ _ _ _ Rest)as(v&SetDep&Install).
assert(Nd:Ya b(strlit "nd")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Nb:Ya b(strlit "dep_n")used)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact N).
assert(Cb:Ya b(strlit "dep_cap")cap)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact C).
pose proof Bounds as[Flo Used Fits Upper];change(w2n hp<=2952790016)in Upper.
destruct(Qgv.copy_call_range b u(var "nd")(var "dep")(var "dep_n")hp(w2n used)(proj1 Mb)Nd ltac:(rewrite n2w_w2n;exact Nb)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Copy)as(Lu&Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YAF(copy_call(var "nd")(var "dep")(var "dep_n"))eq_refl b u _(proj1 Mb)Copy)).
pose proof(Yd4V root b u floor next(w2n hp)(w2n used)Fb Gu ltac:(lia)Range)as Fu.
assert(Ud:Ya u(strlit "nd")hp)by(unfold Ya;rewrite Lu;exact Nd).
assert(Un:Ya u(strlit "dep_n")used)by(unfold Ya;rewrite Lu;exact Nb).
assert(Uc:Ya u(strlit "dep_cap")cap)by(unfold Ya;rewrite Lu;exact Cb).
pose proof(YhSI u v _(var "nd")_ Ud SetDep)as ->.
pose proof(YhSI _ fin _ _ _(YhSH _ cap(Yat u(strlit "dep")(ValWord hp)(strlit "dep_cap")cap ltac:(discriminate)Uc))Install)as ->.
exists hp,used,size,next;split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Un]]]|split;[apply YcJ;[discriminate|apply YaS]|exact(conj Grown(conj Fu Enough))]]].
Qed.
End Qc2Y.

Module Qc2Z.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec QY QdI Qbg Qag QaP Qak QKg QJ Qaf Qaw Qbf Qae Qac Qad QaI1 QbJ QcY Qbo QaB QgB QasD QasC Qo0 QiZ.
Lemma YhSK {F}(s t:state 64 F)hp:
code s=Yi ->Yo s hp ->Ya s(strlit "mark")hp ->
evaluate(Yc4t,s)=(None,t) ->Yy t=Yy s/\locals t=locals s.
Proof.
intros C Hp Mark Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "mark")]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "mark"))=Some(ValWord hp))in Mark;rewrite Mark in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(m&E&Arg& ->);injection E as<-.
destruct(YaD(Assign Global(strlit "heap_ptr")(Var Local(strlit "m")))_ _ _ _ eq_refl Body)as(u&Store&Ret).
rewrite(Ypb _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval lookup_kvar set_locals locals]in Store;rewrite Arg in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as<-|discriminate Store].
assert(G:globals s|+(strlit "heap_ptr",ValWord hp)=globals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|Ne];[subst x;symmetry;exact Hp|reflexivity]. }
split;[unfold Yy;cbn[set_locals set_global empty_locals set_globals globals memory dec_clock set_clock];rewrite G;reflexivity|reflexivity].
Qed.
Lemma YhSL q:Ye8N q ->Ye8N(Seq Yc4t q).
Proof.
intros Next F s t hp out rv C H K O Room Run.
destruct(YaD Yc4t q s t rv eq_refl Run)as(u&Release&Tail).
destruct(YhSK s u hp C H K Release)as(Data&L).
apply(Ye8O s t u t out Data eq_refl);apply(Next F u t hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)).
- unfold Yo;rewrite(f_equal snd Data:globals u=globals s);exact H.
- unfold Ya;rewrite L;exact K.
- unfold Ya;rewrite L;exact O.
- exact Room.
- exact Tail.
Qed.
End Qc2Z.

Module Qc2a.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec QY QdI Qbg Qag QaP Qak QKg QJ Qaf Qae Qac Qad QaI1 QbJ QcY Qbo QaB QasD QasC Qo0 QiZ Qc2Z Qc2S Qaw QgB Qbf.
Definition YhSM:=match Yh guestFn_extract_deposit_data with
|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Lemma YhSN:Ye8N(Ye8K Ye8I).
Proof.
intros F s t hp out rv C Hp K O Room Run;split.
- exact(globals_check_sound _ YAF(Ye8K Ye8I)eq_refl s t _ C Run).
- apply(Ye8M Ye8I s t out rv);try assumption;repeat constructor;cbn;lia.
Qed.
Lemma YhSO:Ye8N YhSM.
Proof.
unfold YhSM;cbn[Yh guestFn_extract_deposit_data body].
repeat first[exact YhSN|apply YhSL|apply Ye8P;[vm_compute;reflexivity|reflexivity|reflexivity|] |
apply Ye8Q;[discriminate|discriminate|] |apply Ye8R;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
Theorem YhSP {F}(s t:state 64 F)hp out rv:
code s=Yi ->Yo s hp ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(Yh guestFn_extract_deposit_data,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Proof.
intros C H O Room Run.
change(Yh guestFn_extract_deposit_data)with(Seq(If(Cmp NotEqual(Var Local(strlit "n"))(Const(n2w 576)))(Raise(strlit "BlockErr")(Const(n2w 60)))Skip)
(DecCall(strlit "mark")One(strlit "heap_mark")[]YhSM))in Run.
destruct(YhS1 _ _ _ _ _ _ _ Run)as(_&Tail).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&v&z&last&Args&Look&Call&Body& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Call;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?en)=_=>apply(Ye8O s _ en last out eq_refl eq_refl);
apply(YhSO F en last hp out rv C H);[apply YaS| |exact Room|exact Body]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O.
Qed.
End Qc2a.

Module Qc2b.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNy QaO1 Qae Qad Qa0 QaZ7 QaS2 Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB Qaaf QLF Qgv Qbf QaD QaB QiZ Qo0 Qbo.

Import QasD Qxd Qds Qbw Qag Qbg QaP QgB QLF QaD Qaaf Qbf Qaf Qaa.
Definition YhSQ:=map strlit["dep";"dep_n";"dep_cap"].
Definition YhSR(p:prog 64):=forall F(root s t:state 64 F)floor,mapped s ->Yd4S root s floor ->evaluate(p,s)=(None,t) ->Yd4S root t floor.
Lemma YhSS {F}(root s t:state 64 F)floor:
Yy t=Yy s ->
(forall k,List.In k YhSQ ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
Yd4S root s floor ->Yd4S root t floor.
Proof.
intros Eq Loc(base&used&cap&hp&D&N&C&Bounds&G&W);injection Eq as Mt Gt.
exists base,used,cap,hp;split;[unfold Ya;rewrite Loc by(cbv;auto);exact D|split;[unfold Ya;rewrite Loc by(cbv;auto);exact N|split;[unfold Ya;rewrite Loc by(cbv;auto);exact C|split;[exact Bounds|split;[congruence|intros a A;rewrite Mt;exact(W a A)]]]]].
Qed.
Lemma YhST p:arithmetic_read_only(arithmetic_reader 8)p=true ->
forallb(fun k=>framed k p)YhSQ=true ->YhSR p.
Proof.
intros Check Names F root s t floor M Inv Run;apply(YhSS root s t floor(Ydk _(YbQ 8)p Check s t _(proj1 M)Run));[|exact Inv].
intros k In;pose proof(proj1(forallb_forall _ _)Names k In)as Frame;exact(Ybk _ _ Frame s t _ Run Logic.I).
Qed.
Lemma YhSU p q:YhSR p ->YhSR q ->YhSR(Seq p q).
Proof. intros P Q F root s t floor M I Run;destruct(Ya4 _ _ _ _ Run)as(u&A&B);exact(Q F root u t floor(YQ _ _ _ _ A M)(P F root s u floor M I A)B). Qed.
Lemma YhSV g p q:YhSR p ->YhSR q ->YhSR(If g p q).
Proof. intros P Q F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|];try discriminate Run;destruct(negb _);[exact(P F root s t floor M I Run)|exact(Q F root s t floor M I Run)]. Qed.
Lemma YhSW g p:ordinary_with_bytes p=true ->YhSR p ->YhSR(While g p).
Proof.
intros Safe Body F root s t floor M I Run.
apply(proj2(Ybn0(fun st=>mapped st/\Yd4S root st floor)g p Safe
(fun st X=>conj(proj1 X)(YhSS root st(dec_clock st)floor eq_refl(fun _ _=>eq_refl)(proj2 X))) (fun a b X Ev=>conj(YQ _ _ _ _ Ev(proj1 X))(Body F root a b floor(proj1 X)(proj2 X)Ev))s t(conj M I)Run)).
Qed.
Lemma YhSX key sh e p:~List.In key YhSQ ->YhSR p ->YhSR(Dec key sh e p).
Proof.
intros Fresh P F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|];[|discriminate Run];destruct(bool_decide _)eqn:Sh;[|discriminate Run].
destruct(evaluate(p,_))as[r u]eqn:Body;injection Run as -> <-.
assert(Pre:Yd4S root(set_var key v s)floor).
{ apply(YhSS root s(set_var key v s)floor eq_refl);[|exact I];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
apply(YhSS root u(YcQ s u key)floor eq_refl);[|exact(P F root(set_var key v s)u floor M Pre Body)].
intros k K;unfold YcQ;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End Qc2b.

Module Qc2c.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNy QaO1 Qae Qad Qa0 QaZ7 QaS2 Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB Qaaf QLF Qgv Qbf QaD QaB QiZ Qo0 Qbo.

Import Qc2Y Qc2a QasD Qxd Qag Qbg QaP QgB QLF QaD Qaaf Qbf Qaf Qaa Qc2b Qds.
Lemma YhSY key sh f args p:~List.In key YhSQ ->arithmetic_reader 8 f=true ->
YhSR p ->YhSR(DecCall key sh f args p).
Proof.
intros Fresh Check P F root s t floor M I Run;destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Call&Tail& ->).
rewrite(proj1 M)in Look.
pose proof(YbQ 8 f Check vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 M)Call)as Eq.
set(mid:=set_var key v(set_locals(locals s)z))in*.
assert(Pre:Yd4S root mid floor).
{ apply(YhSS root s mid floor Eq);[|exact I];intros k K;unfold mid,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Mm:mapped mid)by(exact(YQ _ _ _ _ Call M)).
pose proof(P F root mid last floor Mm Pre Tail)as Res.
apply(YhSS root last(YcQ s last key)floor eq_refl);[|exact Res];intros k K;unfold YcQ;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End Qc2c.

Module Qc2d.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNy QaO1 Qae Qad Qa0 QaZ7 QaS2 Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB Qaaf QLF Qgv Qbf QaD QaB QiZ Qo0 Qbo.

Import lemmas.
Import Qc2Y Qc2a QasD.
Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition YhSZ:exp 64:=Op asm.Add[var "dep_n";Const(n2w 192)].
Definition YhSa:exp 64:=Cmp asm.Lower(var "dep_cap")YhSZ.
Definition YhSb:=If YhSa YhSF Skip.
Definition YhSc data n:prog 64:=panLang.Call(Some(None,None))(strlit "extract_deposit_data")
[data;n;Op asm.Add[var "dep";var "dep_n"]].
Definition YhSd data n:=Seq(YhSc data n)(Assign Local(strlit "dep_n")YhSZ).
Lemma YhSe {F}(s:state 64 F)used:Ya s(strlit "dep_n")used ->eval s YhSZ=Some(ValWord(YczV used)).
Proof. intro H;unfold YhSZ;cbn[eval extra.OPT_MMAP];unfold Ya in H;rewrite H;change(Some(ValWord(used+(n2w 192+n2w 0))%w)=Some(ValWord(YczV used)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YhSf {F}(root s t:state 64 F)floor:mapped s ->Yd4S root s floor ->
evaluate(YhSb,s)=(None,t) ->YhSG root t floor.
Proof.
intros M Inv Run;pose proof Inv as(base&used&cap&hp&D&N&Cap&B&Fr).
unfold YhSb in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Eval:eval s YhSa=Some(ValWord(if w2n cap<?w2n(YczV used)then n2w 1 else n2w 0))).
{ unfold YhSa;cbn[eval];rewrite(YhSe s used N);change(FLOOKUP(locals s)(strlit "dep_cap")=Some(ValWord cap))in Cap;rewrite Cap.
cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;destruct(w2n cap<?w2n(YczV used));reflexivity. }
rewrite Eval in Run;destruct(w2n cap<?w2n(YczV used))eqn:Less.
- change(evaluate(YhSF,s)=(None,t))in Run;exact(YhSJ root s t floor M Inv Run).
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;apply N.ltb_ge in Less;exists base,used,cap,hp;auto 7.
Qed.
Theorem YhSg {F}(root s t:state 64 F)floor data n:
mapped s ->YhSG root s floor ->evaluate(YhSd data n,s)=(None,t) ->Yd4S root t floor.
Proof.
intros M(base&used&cap&hp&D&N&Cap&Bounds&Fr&Enough)Run;destruct(Ya4 _ _ _ _ Run)as(u&Extract&AssignN).
pose proof(YczZ _ _ _ _ _ Bounds Enough)as(Addr&Flo&Fits&Inc).
assert(Dst:eval s(Op asm.Add[var "dep";var "dep_n"])=Some(ValWord(base+used)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in D,N;rewrite D,N;change(Some(ValWord(base+(used+n2w 0))%w)=Some(ValWord(base+used)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbC _ _ _ _ _ Extract Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[data;n;Op asm.Add[var "dep";var "dep_n"]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s data), (eval s n)in Args;try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extract_deposit_data")=Some([(strlit "data",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_extract_deposit_data,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Eout:Ya entry(strlit "out")(base+used)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(H:Yo entry hp)by(change(Yo s hp);unfold Yo;rewrite(proj1 Fr),FLOOKUP_UPDATE;reflexivity).
destruct(YhSP entry z hp(base+used)%w rv(proj1 M)H Eout ltac:(pose proof(w2n_lt hp);lia)Body)as(G&W).
pose proof(Yd4V root s z floor hp _ 192 Fr G Flo W)as Fz.
lazymatch type of AssignN with evaluate(_,?u)=_=>pose proof(YhSI u t _ _ _(YhSe u used N)AssignN)as ->end.
exists base,(YczV used),cap,hp;split;[apply Yat;[discriminate|exact D]|split;[apply YaS|split;[apply Yat;[discriminate|exact Cap]|exact(conj Inc Fz)]]].
Qed.
End Qc2d.

Module Qc2e.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNy QaO1 Qae Qad Qa0 QaZ7 QaS2 Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB Qaaf QLF Qgv Qbf QaD QaB QiZ Qo0 Qbo.

Import Qc2Y Qc2a QasD Qxd Qag Qbg QaP QgB QLF QaD Qaaf Qbf Qaf Qaa Qc2b Qds Qc2c Qc2d QaYd.
Lemma YhSh data n:YhSR(Seq YhSb(YhSd data n)).
Proof.
intros F root s t floor M Inv Run;destruct(Ya4 _ _ _ _ Run)as(u&Check&Add).
exact(YhSg root u t floor data n(YQ _ _ _ _ Check M)(YhSf root s u floor M Inv Check)Add).
Qed.
Theorem YhSi:YhSR QaYd.request_loop.
Proof.
unfold QaYd.request_loop;cbn[Qc5.declaration_named Yh guestFn_process_general_purpose_requests body].
repeat first[apply YhSh|apply YhST;[vm_compute;reflexivity|reflexivity] |
apply YhSW;[reflexivity|] |apply YhSU|apply YhSV|apply YhSX;[cbv;intuition discriminate|] |
apply YhSY;[cbv;intuition discriminate|vm_compute;reflexivity|]].
Qed.
End Qc2e.

Module Qc2f.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QaYd Qc2S Qc2R Qrm Qav Qc2X Qc2W Qc2N QH8 Qou Qc5.
Definition Yxy:=match declaration_named(strlit "i")Yh1 with Some(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
End Qc2f.

Module Qc2g.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QaYd Qc2S Qc2R Qrm Qav Qc2X Qc2W Qc2N QH8 Qou Qc2f Qc2b Qaaf QaZJ Qhc QaXx Qad Qbf Qd6.
Definition YhSj:=Seq QaYd.request_loop Yxy.
Definition YhSk:prog 64:=Dec(strlit "dep_n")One(Const(n2w 0))(Dec(strlit "dep_cap")One(Const(n2w 0))(Dec(strlit "i")One(Const(n2w 0))YhSj)).
Lemma YhSl {F}key q(s sys:state 64 F):
reached(Dec key One(Const(n2w 0))q)s sysbody sys ->
let t:=set_var key(ValWord(n2w 0))s in reached(Dec key One(Const(n2w 0))q)s q t/\reached q t sysbody sys.
Proof.
intros R t;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|];inversion E;subst.
repeat match goal with H:eval _ _=Some ?v|- _=>progress cbn[eval]in H;injection H as<- end.
split;[eapply reached_child;[apply reached_root|exact E]|exact Next].
Qed.
End Qc2g.

Module Qc2h.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import Qc2W QH8.
Section Invariant.
Context {F}(start:state 64 F)(lower:N)(I:state 64 F->N->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis stable:forall(s t:state 64 F)cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->I s cap ->I t cap.
Definition YhSm cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
lower<=clock t ->I s cap ->I t next.
Definition YhSn(post:state 64 F->Prop)cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->
I s cap ->post sys.
Hypothesis M:mapped start.
Lemma YhSo(post:state 64 F->Prop)cap next p q:Seq p q<>sysbody ->excludes_site YHr YUQ p=true ->
YhSm cap next p ->YhSn post next q ->YhSn post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(YcxF s sys p q Diff No(path_mapped _ _ _ _ M At)R)as(mid&Run&Sub&Next).
apply(Tail _ _(Yn _ _ _ _ _ _ At Next)Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(YaE _ _ _ _ Sub);lia|exact T].
Qed.


Lemma YhSp(post:state 64 F->Prop)cap k sh f args q ps body rt:
FLOOKUP Yi f=Some(ps,(body,rt)) ->
YhSn post cap body ->
(forall s ls outsh t rv,let en:=set_locals ls(dec_clock s)in reached root start(DecCall k sh f args q)s ->QJ.entry_call s f args body ls outsh ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->I en cap ->I t cap) ->
YhSn post cap q ->YhSn post cap(DecCall k sh f args q).
Proof.
intros Fn Within Returned Tail s sys At R Cut T;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Ent;destruct H as(vs&Args&Look&NZ);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Fn Look)as Eq;subst end.
- lazymatch type of Next with reached _ ?st _ _=>apply(Within st sys(reached_child _ _ _ _ _ _ At Edge)Next Cut);exact(stable s st cap eq_refl eq_refl eq_refl eq_refl T)end.
- lazymatch goal with Run:evaluate(body,?en)=(Some(panSem.Return ?rv),?t),N:reached _ ?st _ _|- _=>
assert(Visit:reached root start body en)by(eapply reached_child;[exact At|eapply bound_run;exact Ent]);
pose proof(YaE _ _ _ _ Next)as Bound;change(clock sys<=clock t)in Bound;
pose proof(Returned s _ _ t rv At Ent Visit Run ltac:(lia) (stable s en cap eq_refl eq_refl eq_refl eq_refl T))as Out;
apply(Tail _ sys(reached_child _ _ _ _ _ _ At Edge)Next Cut);
exact(stable t st cap eq_refl eq_refl eq_refl eq_refl Out)end.
Qed.
Lemma YhSq(post:state 64 F->Prop)cap p:excludes_site YHr YUQ p=true ->YhSn post cap p.
Proof. intros No s sys At R;pose proof(YaT _ _(proj1 header_excludes_system)p s _ _(proj1(path_mapped _ _ _ _ M At))No R)as Bad;discriminate Bad. Qed.
End Invariant.
End Qc2h.

Module Qc2i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qaq Qak QY Qcc QNO QSq.

Theorem YhSr {F}(s t:state 64 F)bo arr pl rows n bs cell rv:
mapped s ->w2n pl+64<=w2n bo ->
(forall idx,YFj s bo arr idx ->w2n idx<8) ->
YbP s bo arr pl rows n bs cell ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YbP t bo arr pl rows n bs cell.
Proof.
intros M PlBefore Bound(Payload& (idx&Journal) &Index&
hp&directory&parts&records&zones&keybuf&floor&
Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg)Run.
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Ix.
pose proof(Ycz7 _ _ _ _ Journal)as Output.
pose proof Journal as(h&key&log&bs0&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Out as(Bo&Width& (q&Q&Fit&Hi) &Fields);rewrite H in Q;injection Q as<-.
destruct(Yefd s t hp bo arr idx rv M H Output Ix Run)as(top&Gl&Grow&Count&Frame).
pose proof(Yeff s t hp bo arr idx rv M H Output Ix Run)as Keep.
destruct(Yefi s t bs pl rows n bo arr idx rv M(proj1 Payload)Journal Ix Index Run)as(NewIndex&Transport).
assert(Top:Yo t top)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
assert(PlWords:forall a,YB pl 64 a ->memory t a=memory s a)
by(apply(Keep pl 64 ltac:(lia));unfold YU;left;lia).
split;[now rewrite Gl,FLOOKUP_UPDATE|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;unfold Yj in*;rewrite PlWords;try assumption;
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exists(idx+n2w 1)%w;exact(Yefe s t bo arr idx rv M Journal Ix Run)|split;[exact NewIndex|]].
exists top,directory,parts,records,zones,keybuf,floor;split.
+refine(Ypj s t hp top directory parts parts records zones Dir M D B Top ltac:(lia) (or_introl eq_refl)_ _).
*now rewrite Gl,FLOOKUP_UPDATE.
*intros base len Piece.
destruct(Ync s hp directory parts records zones Dir base len Piece)as(_&_&Last).
pose proof(YuU s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address base len Piece)as Begin.
apply(Keep base len Last);unfold YU;right;lia.
+split;[exact(Transport hp top parts records zones H Top Views)|].
split;[exact Address|split;[lia|split;[now rewrite Gl,FLOOKUP_UPDATE|auto]]].
Qed.

Import Qc2W Qou Qbo Qam Qay QH8 Qc2X Qaf Qaa Qac.
Lemma YhSs {F}(s:state 64 F)bo arr cap idx:
Yvg s bo arr cap ->YFj s bo arr idx ->w2n idx<=cap.
Proof.
intros(q&Bound&hp&key&bs&tab&H&Sk&Low&Gap&Out&Read)J.
destruct(Ycz7 _ _ _ _ J)as(h&k&b&t&H' &Sk' &Low' &Gap' &Out' &Read').
destruct Out as(_&_&_&Fields);destruct Out' as(_&_&_&Fields').
destruct(Fields 64 q(or_intror(or_introl eq_refl)))as(_&_&Val).
destruct(Fields' 64 idx(or_intror(or_introl eq_refl)))as(_&_&Val').
rewrite Val in Val';injection Val' as<-;exact Bound.
Qed.
End Qc2i.

Module Qc2j.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QaYd Qc2S Qc2R Qrm Qav Qc2N QH8 Qou Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e Qcc Qc2W Qc2X Qaaf.
Local Definition YhSt {F}(s t:state 64 F)bo arr:=
forall cap,Yvg s bo arr cap ->Yvg t bo arr cap.




 
Local Lemma through_request_decl {F}(start:state 64 F)k sh expr q bo arr pl rows n bs cell:
mapped start ->
(forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->
YbP s bo arr pl rows n bs cell ->
exists t,reached q s Yxy t/\reached Yxy t sysbody sys/\
YbP t bo arr pl rows n bs cell/\ YhSt s t bo arr) ->
forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->
reached(Dec k sh expr q)s sysbody sys ->YbP s bo arr pl rows n bs cell ->
exists t,reached(Dec k sh expr q)s Yxy t/\reached Yxy t sysbody sys/\
YbP t bo arr pl rows n bs cell/\ YhSt s t bo arr.
Proof.
intros M Tail s sys At R Cat.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next
(YyP s(set_var k val s)bo arr pl rows n bs cell(path_mapped _ _ _ _ M At)eq_refl Cat))
as(t&To&Rest&Ct&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
End Qc2j.

Module Qc2k.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qrm Qav.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QaYd Qc2S Qc2R Qrm Qav Qc2X Qc2W Qc2N QH8 Qou Qc2e Qc2g Qc2f Qc2h Qc2i Qcc Qcr Qdf.

Section RequestSuffix.
Context {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs cell:word 64).
Local Definition catalog(s:state 64 F):= (YbP s bo arr pl rows n bs cell).
Local Abbreviation counted s cap:=(Yvg s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;split;[exact(counted_same bo arr s t cap W G A B Count)|].
pose proof Cat as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
apply(YeCP s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold Yo;now rewrite G) (conj(N.le_refl _)(proj2 Range))A B).
- intros a _ _;now rewrite W.
- intros k _;now rewrite G.
- exact Cat.
Qed.



End RequestSuffix.

Import Qc2j.



Import QaZH Qgx.
Lemma YhSu input ctxt s0 k s sys lower bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yh1 s ->reached Yh1 s sysbody sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YbP s bo arr pl rows n bs cell ->w2n pl+64<=w2n bo.
Proof.
intros D start At Reach Cut U P((Bs&_&PlEnd&_) & (idx&Journal) &_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ycz5 input ctxt s0 k sys lower D(Yn _ _ _ _ _ _ At Reach)Cut U P)
as(key&out&owner&_&BoSys&_&BsSys&Order).
destruct Journal as(h&buf&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_).
rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")Ynq Yh1=true)Reach)),Bo in BoSys.
rewrite(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init)_ _ _ _ C
(eq_refl:keeps_key(strlit "bs")Ydj Yh1=true)Reach)),Bs in BsSys.
injection BoSys as<-;injection BsSys as<-;lia.
Qed.
End Qc2k.

Module Qc2l.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2V Qc2W Qc2X Qcc.
Local Abbreviation catalog:=YbP.
Lemma YhSv {F}(s t:state 64 F)v:
mapped s ->evaluate(YRv,s)=(Some(panSem.Return v),t) ->
exists en fin rv,reached YRv s sysbody en/\
evaluate(sysbody,en)=(Some(panSem.Return rv),fin) /\Yl en=Yl s/\
Yl t=Yl fin/\clock t=clock fin.
Proof.
intros Ms Run.
change YRv with(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]YhRw:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(YhRw,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YhRw,cont))as[o last]eqn:Post;injection Run as -> <-.
destruct(YhS1 _ _ _(panLang.Return(Var Local(strlit "out")))cont last v Post)as(_&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
exists en,z,v0;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|].
split;[exact Body|repeat split;reflexivity].
Qed.




Import Qc2k.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
End Qc2l.

Module Qc2m.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcc QLG Qez Qc1 Qb1 Qar Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaV QbL Qad QaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import Qc2V QnS QBS Qbo Qa1 QaNR Qay QbD QU.
Local Abbreviation body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YhSw {F}(start s e:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start body s ->
YRu s e ->YbP s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor target,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya s(strlit "target")target/\Ya e(strlit "addr")target/\
YaZ e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M B U P Cut At(mid&ls&rt&Fresh& (vs&Args&Look&Tick) & ->)C CellOrder.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&buf&floor&
Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeFy start s mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor
M B Site U P Cut Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx&log&_&J&Al&Low&High&Group&Active).
assert(Cm:code mid=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Fresh)(YP _ _(proj1 M)_ _ At))).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[arg|]eqn:A in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cm,Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as Local Rt;subst.
apply andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye9 arg(eq_sym Value))as[target ->].
exists tx,log,buf,directory,floor,target;split;[exact J|split;[exact Buf|split;[exact(proj1 Bound)|split;[exact Low|split;[exact Al|split;[exact High|]]]]]].
split;[unfold Ya;rewrite(YhE _ _ _ _ Fresh)in A;exact A|split;[reflexivity|]].
lazymatch goal with|- YaZ ?e _ _ _ _ _ _ _ _ _/\ _=>exact(YGZ bs pl rows n bo arr tx log buf cell directory floor mid e eq_refl(conj Group Active))end.
Qed.
End Qc2m.

Module Qc2n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbl Qp8 QJ Qaf QT QN Qaa QaCo Qq2 QaCp Qax QG Qau QQ Qam Qbo Qac QaL Qgq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfs QaNR QpM QahY Qa9 QeL Qan QcB Qah ProtectedGlobal QpH QaRU QqF QU QaRV.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Local Theorem YhSx {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start YAe u/\evaluate(YAe,u)=(Some(panSem.Return ret),v) /\
globals last=globals v/\reached YCJ last sys s/\code last=Yi.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&_).
assert(Mark:YHr sys=true)by reflexivity.
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcx _ _ 13 Yo7 main sys s Closed C Spine(eq_refl:YHr sys=true)More)as(x&Prefix&To).
pose proof(YcRQ 13 Yo7 main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y48 YCJ)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y48 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y48,x)=(None,_) |- _=>destruct(Yc1 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YAe,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.

Theorem YhSy {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->
Ya s(strlit "target")ptr ->w2n YG<=w2n ptr.
Proof.
intros M Base Root Ptr.
destruct(YcRN true start s ptr(proj1 M)Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcRO true key Good)as Member.
assert(Target:FLOOKUP(globals s)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct(YhSx start s(proj1 M)Root)as(u&v&ret&last&At&Run&Gl&From&Code).
destruct(YdaE start u v key ret Member M Base At Run)as(p&nib&K&_&_&_&Sp).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yak _ _ Closed _ _ _ _ Code((proj1(forallb_forall _ _))Keys key Member)From)),Gl,K in Target.
injection Target as<-;exact Sp.
Qed.
End Qc2n.

Module Qc2o.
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
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc2m Qc2V Qc2n QaYW QaM Qcr QrW Qca.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YhSz input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YRu s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YbP s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor target,system_builder_geometry s bs tx arr buf floor/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Ya s(strlit "target")target/\Ya e(strlit "addr")target/\
w2n YG<=w2n target/\w2n target+24<=w2n bs/\
YaZ e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor/\
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start Out Site U P Direct Visit Run Cut C Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(YaE _ _ _ _ Visit)as Ce.
destruct(YhSw start s e lower bo arr pl rows n bs cell M B U P ltac:(lia)Root Direct C Cell)
as(tx&log&buf&dir&floor&target&J&Buf&Floor&Arr&Al&High&Target&Addr&Gr&Cat).
pose proof(YhSy start s target M B Root Target)as Sp.
destruct(Ycx1 input ctxt s0 k s target D Root Target)as(hdr&Name&Near).
pose proof(proj1(proj1 C))as Bs;rewrite Bs in Name;injection Name as<-.
destruct(Yo0 input ctxt s0 k out checked s D Out Site)as(owner&Global&Sk).
rewrite Bs in Global;injection Global as<-.
pose proof(Yva input ctxt s0 k out checked s _ _ D Out Site Bs Sk)as KeyLow.
pose proof C as(_&_&_&h&d&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEnd&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeGC bs pl rows n bo arr tx log buf cell dir floor Cell High KeyEnd ltac:(lia)
input ctxt s0 k out e t target lower rv D Out(Yn _ _ _ _ _ _ Site Visit) (conj Gr Cat)
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Run Cut)as(Gt&Catt).
exists tx,log,buf,dir,floor,target;split;[constructor;try assumption;unfold Yaj;lia|].
exact(conj J(conj Target(conj Addr(conj Sp(conj Near(conj Gr(conj Cat(conj Gt Catt)))))))).
Qed.
End Qc2o.

Module Qc2p.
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
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qavb QfP Qavd QG9 Qcr QeQ Qbs Qaq Qcl Qaz Qby Qad QZ Qb5 Qgg Qf7 QcB QaM.
Import QaYW Qah ProtectedGlobal Qfs QeL QaT Qbk QlK Qjb QdE Qh8 Qa9.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Lemma YhT0 input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start checked s ->reached checked s p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe(eq_refl:Ye7 Yd3 YHr YMJ checked=false)Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full)).
exact(Y20 input ctxt s0 k st D Visit).
Qed.
Theorem YhT1 input ctxt s0 k out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n YG<=w2n pl ->
(forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->
reached QG.entry_call start Yas out ->reached Yas out checked sys ->
reached checked sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->
YbP sys bo arr pl rows n bs cell ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,YgS pl bo a ->memory last a=memory en a.
Proof.
intros D start Sponge NibOrder Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&
hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo0 input ctxt s0 k out checked sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yva input ctxt s0 k out checked sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeHH pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above&Apart).
destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R&W).
refine(proj2(YeHM bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)
Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
destruct(QaYW.Ycx2 input ctxt s0 k sys _ v D Root AtW)
as(nibOwner&nib&Owner&Nib&NibBs).
pose proof(YhT0 input ctxt s0 k sys _ v D Root AtW)as Eq;rewrite Nib in Eq.
pose proof(NibOrder nib(eq_sym Eq))as NibLow.
pose proof(Yn _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YB in W;lia).
refine(eq_trans _ Seen).
apply(YjQ v z a ret(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End Qc2p.

Module Qc2q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qcc Qc2V QGN Qc1.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition YhT2:=Eval vm_compute in call_closure 5000[] [strlit "ext_code_of"].
Definition YhT3 f:=existsb(fun k=>bool_decide(k=f))YhT2.
Example checked_ext_globals_ok:
forallb(fun k=>forallb(Qah.entry_ok k YhT3)(functions guestAst) &&
keeps_key k YhT3 ext)Yhv=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhT4 {F}(s e t:state 64 F)rv:
mapped s ->YRu s e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->
forall k,List.In k Yhv ->
FLOOKUP(globals e)k=FLOOKUP(globals s)k/\ FLOOKUP(globals t)k=FLOOKUP(globals e)k.
Proof.
intros M(mid&ls&rt&Fresh&Ent& ->)Run k In.
pose proof checked_fresh_catalog_globals as Fr;pose proof checked_ext_globals_ok as Ex.
rewrite List.forallb_forall in Fr,Ex;specialize(Fr k In);specialize(Ex k In).
apply Bool.andb_true_iff in Fr as(Fc&Fk);apply Bool.andb_true_iff in Ex as(Ec&Ek).
split;[exact(Yap _ _ Fc(_,s)(proj1 M)Fk _ _ Fresh)|].
exact(Yap _ _ Ec(ext,set_locals ls(dec_clock mid))
(proj1(YQ _ _ _ _ Fresh M))Ek _ _ Run).
Qed.
End Qc2q.

Module Qc2r.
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
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc2m Qc2V Qc2n QaYW QaM Qcr QrW Qca.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Import Qc2o Qc2p Qc2q QZE QeG QfP Qd6 QdE QcB Qak QY QZ.
Theorem YhT5 input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->
(forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->
w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YRu s e ->reached checked s ext e ->
evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YbP e bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell.
Proof.
intros D start Out Site U P Sponge Order Cell C Direct Visit Run Cut Before.
destruct(YhSz input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell D Out Site U P Direct Visit Run Cut C Cell)
as(tx&log&buf&dir&floor&target&Geo&Log&Arg&Addr&Sp&Near&Gr&Cat&Gt&Catt).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
pose proof(YhT4 s e t rv Ms Direct Run)as Keys.
destruct Geo as[Buf KeyOrder KeyEnd Arr Al High Floor].
assert(EGeo:system_builder_geometry e bs tx arr buf floor).
{ constructor;try assumption;unfold YbA;rewrite(proj1(Keys(strlit "bal_key_buf")ltac:(unfold Yhv;cbn[List.In];tauto)));exact Buf. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj1(Keys(strlit "journal")ltac:(unfold Yhv;cbn[List.In];tauto)));exact Log. }
pose proof(proj1(proj1 Before))as Bs.
destruct(Yo0 input ctxt s0 k out ext e D Out(Yn _ _ _ _ _ _ Site Visit))as(owner&Be&Sk).
rewrite Bs in Be;injection Be as<-.
assert(Covers:forall a,YgS pl bo a ->memory t a=memory e a).
{ unfold Yaj in KeyOrder.
assert(Low:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
exact(YhT1 input ctxt s0 k out s e t lower bs pl rows n bo arr tx log buf cell dir floor target rv D
Sponge Order Out Site Visit Arg Addr C Gr Cat Cell High ltac:(lia)ltac:(lia)Low ltac:(lia)U P Run Cut). }
destruct Before as(Payload& (idx&Journal) &_).
pose proof Journal as(h&key&j&hdr&tab&_&_&_&_&_&_&_&_&Old&_).
pose proof Gt as(hp&os&fs&Hp&_&Limit&BsEnd&TxEnd&Bst&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
apply(Yeoz e t bs pl rows n bo arr tx log buf cell dir floor idx idx EGeo Journal Sk Bs Je);
try assumption.
- intros key0 In;exact(proj2(Keys key0 ltac:(unfold Yhv;cbn[List.In]in*;tauto))).
- destruct Old as(Bo&Bound&_&Fields).
split;[rewrite(proj2(Keys(strlit "bo")ltac:(unfold Yhv;cbn[List.In];tauto)));exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact Hp|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&Mem&W).
split;[exact Fit|split;[now rewrite Dom|]].
unfold Yj;rewrite Covers;[exact W|unfold YgS;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto].
- destruct Payload as(_&Low&End&Rows&Size&Values&Count);split;[exact Bst|].
repeat split;try assumption;unfold Yj;rewrite Covers by(unfold YgS;cbn[List.In];tauto);assumption.
Qed.
End Qc2r.

Module Qc2s.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2V Qc2W Qc2X Qcc.
Local Abbreviation catalog:=YbP.

Import Qc2l Q9g Qc2r Qan QdE QcB QY Qcr.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Lemma YhT6 {F}(s:state 64 F)bo arr pl rows n bs cell idx:
catalog s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->
Yvg s bo arr(w2n idx).
Proof.
intros(_& (j&J) &_)Word.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Word in W;injection W as<-;exists idx;split;[lia|exact(Ycz7 _ _ _ _ J)].
Qed.
End Qc2s.

Module Qc2t.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEY QaA Qb1 Qar QcW QbG QacS Qtc Qdq Qdw Qb5 QaL QaX QU QaJ QbO Qfc Qeh QaB Qac QaV Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qcc Qtf Q2h Qau QbV.
Import finite_map.
Import QavT QZE Qb37 Qd6 Qrm Qco QaD0 Qbo Qay QfP Qa1 Qc20 Qbv QavV Qc28 Qaw4 QaR Qyk Q9g QCE QAS QaF Qdk Qez QEY QY Qmb Qc29.

Import Q6X Qc2Q.

 






 



Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import panLang.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qac Qaz Qas Qca QeR Qes Qf3 QaC QFL.

Import Qbs Qfe Qcr Qfx QaI Qbb Qey Qd2 Qar Qdw Qdq Qev Qde Qcn Qai QUT Qoh Qaq Qa5 QaO.
Import alignment.
Import QIk QFL.


Import QaY6.


Import Qdn Qjw QbO QaD0 QeJ Qbv QE8 Qc2E QQd QOf QbX3 Qaz QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Qc2A Q4U QjY Q2h Qgx QrZ QZ Qc2C Qc2B QiL Qf7 Qgg QbIh Qc6 Qgj Qbo QcU QaYI QzI Qgb Qfj Qoh QlS Qve Qno Qc2G Qbj Qio Qb0U QbG QaA QaNR Qc2O Qou Qc2L QaI Qfi QaZH QrW Qc2F QLu Qc2H Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai Qc2I Qcf.

Import extra.
Import asm.
Import QN QT QJ QQ QG Qab Qa7 Qdi Qpp QqU Qbi Qb0 QaY QaN Qag Qea QcD QxN Qlr Qdw Qb5 Qvb QpR Qlz QoG QiK QmK QRF QjY Qc1 QEV Qcc Qb0d QbX8 QaM Qai Qbr Qaa Qaf Qad QaB Qbo Qay Qam QY Qxr Qou Qv9 Qdb Qac QaV QmJ Qc2s Qc2W.
Import SourceSemantics Parameters.
Import Qn1 Qaq Qaf QIW Qdw Qfe Qb5 Qaz Qfx Qa7 Q6V QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea Qlr Qdb Qbr Qbo QeD QIb Qbh Qau Qaj QSE QgE Qb5y Qas Qa5 Qio QzS QbO Qco Qeu Qag QcD QPo QfF QdT Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc QsX QpR.
 
 
Definition YPy(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=
forall en u v,reached(Yh guestFn_process_unchecked_system_transaction)sys QaL.Ych en ->
evaluate(QaL.Ych,en)=(Some(panSem.Return v),u) ->lower<=clock u ->memory u a=memory en a.
Definition YhT7(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=
forall w,reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe w ->
(forall en z out,Yl en=Yl w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf en ->reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached Ybf en p st ->YN p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,Yl en=Yl w ->forall u v,reached QG.entry_call start Ybf en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(Ybo,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a).

Import panLang.
Local Lemma YhT8:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(QaL.Ych,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YhT9(start sys:state 64 HostMemory.HostMemory)lower(a:word 64):
code sys=Yi ->YPy start sys lower a ->
(forall u v,reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc u ->evaluate(Ybo,u)=(None,v) ->memory v a=memory u a) ->
YhT7 start sys lower a.
Proof.
intros C Pm Keep w W;split.
{ intros en z out Same Actual Visit Call Cut req Lo Hi p st args pc ls sh v u Path Here Enter Eval.
pose proof(YdLT Path)as Reach.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Reach Step)as Child.
pose proof(YaO _ _ _ _ Child)as T;rewrite Call,Eval in T;cbn[snd]in T.
destruct Enter as(vs&Args&Lookup&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _(Yn _ _ _ _ _ _ Actual Reach))
YhT8 Lookup)as ->.
exact(Pm _ u v(Yn _ _ _ _ _ _ Actual Child)Eval ltac:(lia)). }
intros en z out Same u v Visit Call Here Mem G Cl Out req Lo Hi Inc0 Cut;exact(Keep u v Here Inc0).
Qed.
End Qc2t.

Module Qc2u.
Import QaM Qab QbWY QIZ Qcc Qaj Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbG Qar Qai QbV Qfc QaL QU Qaa Qac QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


 

 
Import QaL Qb4j Qb5.
 
Import Qbpy Qbq0 Qc2t QavU QVA QbnM.
Theorem YhTA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y7T sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax actual ->Ya actual(strlit "msg")message ->
evaluate(Yax,actual)=(Some(panSem.Return(ValWord frame)),final) ->
forall a,w2n a+8<=w2n message ->memory final a=memory actual a ->YPy start sys lower a.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(Yh5N input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ych process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh5R input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)
as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(Cs:code sys=Yi)by exact(YP _ _(proj1 Mo)_ _ Site).
assert(actual=after)by(eapply YMV;[exact Cs|eapply Yn;[exact Here|apply Yqm]|exact(Yn _ _ _ _ _ _ Body(Yn _ _ _ _ _ _ TailAt(Yqm after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _<-.
unfold Ya in Message,Msg;rewrite Msg in Message;injection Message as<-.
intros a Low Keep en z v Entry Eval Clock.
assert(en=process)by exact(YeH0 sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _<-.
change(memory(Yl mid)a=memory process a);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg a Low)).
Qed.

Lemma YhTB input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->
YbP b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YW1 start b lower M(Yae _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXh input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_).
rewrite BeB,Be in Name;injection Name as<-.
destruct(Entry _ hpE Hp Room)as(_&BoB).
destruct Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (N&_) &_) &_).
rewrite BoB in N;injection N as<-;exact Room.
Qed.
End Qc2u.

Module QR8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae Qcj Qkj Qaq QaQ Qac QbR QaI Qad Qb9 QlS Qbb QaW Qbd Qas QY QaH QkX Qbj Qb7g Qbz Qy6 QzK QO3 Qb7h QM9 QNG QZ Qbt.

 
Definition scan_kept {F}(u:state 64 F)(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:=
(b=bs/\len=80) \/(b=tx/\len=72) \/
exists r,List.In r rows/\Yx r<>Yaa(memory u)bs 72/\Yx r<>Yaa(memory u)tx 40/\YZ r b len.

Lemma YhTC {A B}(R:A->B->Prop)xs ys y:List.Forall2 R xs ys ->List.In y ys ->exists x,List.In x xs/\R x y.
Proof. intros H;induction H as[|x y0 xs ys Rxy _ IH];[intros[]|intros[<-|I];[exists x;split;[now left|exact Rxy]|destruct(IH I)as(x' &I' &R');exists x';split;[now right|exact R']]]. Qed.

Lemma YhTD {F}(u v:state 64 F)(K:word 64->N->Prop)base len off:
Yb8 K u v ->K base len ->off+8<=len ->w2n base+len<dimword 64 ->Yj v base off=Yj u base off.
Proof. intros Keep Kb O Fit;unfold Yj;apply(Keep base len _ Kb);unfold YB;rewrite Yq by lia;lia. Qed.

Lemma YhTE(a b:word 64):panSem.Word a=panSem.Word b ->a=b.
Proof. intros E;now injection E. Qed.

 
Theorem YhTF {F}(u v:state 64 F)bs tx buf arr dir hu os fs:
memaddrs v=memaddrs u ->be v=be u ->Yo u hu ->
List.Forall2(YaR u bs)(block_rows++[YaF])os ->List.Forall2(YaR u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe u hu r) ->
w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,Yo v h ->w2n hu<=w2n h) ->
Yb8(scan_kept u bs tx(os++fs))u v ->Yro u v ->
YMu v dir buf ->w2n buf<=w2n(Yaa(memory v)tx 40) ->
(forall h r,Yo v h ->Ybe v h r ->Yx r=Yaa(memory v)bs 72 ->YaB v h r) ->
Ysh v bs ->
Yj8 u bs tx buf arr ->Yj8 v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0&H0&G0&I0).
assert(h0=hu)by(unfold Yo in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:Yaa(memory v)bs 72=Yaa(memory u)bs 72).
{ change(theWord(Yj v bs 72)=theWord(Yj u bs 72));f_equal;apply(YhTD u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:Yaa(memory v)tx 40=Yaa(memory u)tx 40).
{ change(theWord(Yj v tx 40)=theWord(Yj u tx 40));f_equal;apply(YhTD u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
 
assert(KeptReady:forall r,List.In r(os++fs) ->Yx r<>Yaa(memory u)bs 72 ->Yx r<>Yaa(memory u)tx 40 ->Ybe v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yly u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
 
assert(Same:forall base specs rows p spec len,(base=bs/\len=80 \/base=tx/\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->
List.Forall2(YaR u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->
List.In spec specs ->YaR v base spec p ->Ybe v hv p ->
Yx p<>Yaa(memory v)bs 72 ->Yx p<>Yaa(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybl u base specs rows spec Rows Ins)as(pre&r&post&Eq&Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_&Gp) &_);destruct Rr as((_&Gr) &_).
assert(Cell:Yj v base(record_offset spec)=Yj u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)];
[apply(YhTD u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YhTD u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply YhTE in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Ya7 v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yx p=Yaa(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yx p=Yaa(memory v)tx 40))as[E40|N40].
{ pose proof(YtS v hv p b len Rp PS)as Above.
pose proof(proj2(Span hv ix Hv G' I' c k Sg))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YhTC _ _ _ _ B' In)as(spec&Is&Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))Yf1c Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YhTC _ _ _ _ T' In)as(spec&Is&Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yf1d Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
End QR8.

Module Qc2v.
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
Import QzK QO3 QM9 QfH Qai Qan QcB QeG Q95 QnS Qaj Qaz QbV QbG Qkj Qbz Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w Qa5 QBh QFm QmS QR8 Qy6 Qb7p Qbj Qbnb QayZ QcN QboA.

Definition YwF {F}(s:state 64 F)bs:=
forall bw,Yj s bs 32=panSem.Word bw ->Yd6 s bw.

Lemma YhTG {F}(u v:state 64 F)bs:
Yl v=Yl u ->YwF u bs ->YwF v bs.
Proof. intros E Em;change(YwF(Yl v)bs);now rewrite E. Qed.

Lemma YhTH {F}(s t:state 64 F)bs(K:word 64->N->Prop)len os hp:
List.Forall2(YaR s bs)block_rows os ->
(forall r,List.In r os ->Ybe s hp r) ->
w2n bs+len<dimword 64 ->40<=len ->K bs len ->
(forall q,List.In q os ->Yau q=20 ->Yj s bs 32=Word(Yx q) ->K(Yx q)88) ->
Yb8 K s t ->YwF s bs ->YwF t bs.
Proof.
intros Bl Rd Fit Low Region Header Keep Empty bw Slot.
rewrite(YhTD s t K bs len 32 Keep Region Low Fit)in Slot.
destruct(Ybl s bs _ os(Build_record_table 32 20 24 32)Bl ltac:(cbn;tauto))
as(xs&q&ys&Eq& (_&Stamp) &Width&_).
assert(Q:List.In q os)by(rewrite Eq;apply List.in_elt).
change(Yj s bs 32=Word(Yx q))in Stamp.
rewrite Stamp in Slot;injection Slot as<-.
pose proof(YPB s hp q(Yx q)88(Rd q Q)(or_introl(conj eq_refl eq_refl)))as Bound;pose proof(w2n_lt hp)as HpLim.
pose proof(Header q Q Width Stamp)as H.
unfold Yd6,Yj.
apply eq_trans with(memory s(Yx q+n2w 56)%w);[|exact(Empty _ Stamp)].
apply(Keep _ _ _ H);unfold YB;rewrite Yq;lia.
Qed.

Lemma YhTI {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe s hp r) ->
List.NoDup(map Yx((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->Yb8(scan_kept s bs tx(os++fs))s t ->
YwF s bs ->YwF t bs.
Proof.
intros Bl Tl Rd ND Fit Keep.
destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&T& ->).
inversion T as[|spec mark sl ol Bound Nil];subst;inversion Nil;subst.
assert(Incl:forall q,List.In q prefix ->List.In q((prefix++[mark])++fs)).
{ intros q I;apply in_or_app;left;apply in_or_app;now left. }
refine(YhTH s t bs _ 80 prefix hp B(fun q I=>Rd q(Incl q I))Fit ltac:(lia)
(or_introl(conj eq_refl eq_refl))_ Keep).
intros q I W Stamp;right;right;exists q;split;[exact(Incl q I)|split;[|split]].
- destruct Bound as((_&M) &_);change(Yj s bs 72=Word(Yx mark))in M.
change(Yx q<>theWord(Yj s bs 72));rewrite M.
rewrite<-!List.app_assoc in ND;apply(YeYp prefix _ q mark ND I);now left.
- destruct(Ybl s tx _ fs(Build_record_table 40 52 56 8)Tl ltac:(cbn;tauto))
as(us&codeRow&vs&C& (_&Code) &Size&_).
change(Yj s tx 40=Word(Yx codeRow))in Code.
change(Yx q<>theWord(Yj s tx 40));rewrite Code;intro E.
assert(J:List.In codeRow((prefix++[mark])++fs))by(apply in_or_app;right;rewrite C;apply List.in_elt).
pose proof(Ya7 s hp hp q codeRow(Rd q(Incl q I))(Rd codeRow J)E)as Same.
change(Yau codeRow=52)in Size;congruence.
- left;split;reflexivity.
Qed.
End Qc2v.

Module Qc2w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdS Qfx Qbd QaQ QIW Qc2v QcN QsX QY Qaz.
Open Scope N_scope.

 
Definition YfI {F}(s:state 64 F)bs tab:=
Yj s bs 32=Word tab/\Yd6 s tab/\
w2n bs+80<=w2n tab/\w2n tab+88<=w2n(YE bs).

Theorem YhTJ {F}(s:state 64 F)bs arr:
sourceBase<=w2n bs ->Yr1 s bs ->
Ye0 s bs arr/\exists tab,YfI s bs tab.
Proof.
intros Low Init;split.
- exact(Yexh s bs(YE bs)arr Low Init(N.le_refl _)).
- destruct Init as(L&_&Rows).
destruct(YcQw s bs _ _(List.app block_rows(cons YaF nil)) (Build_record_table 32 20 24 32)
ltac:(right;right;right;left;reflexivity)Rows)
as(tab&stop&A& ((_&Slot) &Size& (ks&ns&os&half&_&_&Empty&_)) &B).
exists tab;split;[exact Slot|split;[exact Empty|lia]].
Qed.

Lemma YhTK {F}(s t:state 64 F)bs tab:
YfI s bs tab ->Yj t bs 32=Yj s bs 32 ->
Yj t tab 56=Yj s tab 56 ->YwF t bs.
Proof.
intros(Slot&Empty&_)H R bw W;rewrite H,Slot in W;injection W as<-.
unfold Yd6;rewrite R;exact Empty.
Qed.
End Qc2w.

Module Qc2x.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa7 QQ QN QT QJ Qaf QaT QKd QaM Qdw Qb5 Qdq QTl.
Open Scope N_scope.

 
Fixpoint pcalls(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>pcalls a+pcalls b
|Dec _ _ _ a|While _ a=>pcalls a
|DecCall _ _ _ _ a=>S(pcalls a)
|Call _ _ _=>1
|_=>0 end.
Fixpoint passigns(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>passigns a+passigns b
|Dec _ _ _ a|While _ a|DecCall _ _ _ _ a=>passigns a
|Assign _ _ _=>1
|_=>0 end.
Definition fp(p:prog 64):nat*nat*nat:=(psize p,pcalls p,passigns p).
Definition fp_eqb(x y:nat*nat*nat):bool:=Nat.eqb(fst(fst x))(fst(fst y)) &&Nat.eqb(snd(fst x))(snd(fst y)) &&Nat.eqb(snd x)(snd y).
Lemma YhTL x:fp_eqb x x=true.
Proof. unfold fp_eqb;now rewrite !Nat.eqb_refl. Qed.
 
Definition YhTM(n:nat*nat*nat)(p:prog 64):bool:=match p with
|Dec _ _ _ a=>fp_eqb(fp a)n
|Seq a b|If _ a b=>fp_eqb(fp a)n||fp_eqb(fp b)n
|While _ a=>fp_eqb(fp a)n||fp_eqb(fp p)n
|DecCall _ _ _ _ q=>fp_eqb(fp q)n
|Call(Some(_,Some(_,(_,h))))_ _=>fp_eqb(fp h)n
|_=>false end.

 
Lemma YhTN {F}(n:nat*nat*nat)root(t en:state 64 F)q:
fp root<>n ->YeZ(YhTM n)root=[] ->code t=Yi ->
reached root t q en ->fp q=n ->clock en<clock t.
Proof.
intros Root Sites C R Q;inversion R as[E1 E2|p u q' x Rp Step E1 E2];subst;[congruence|].
assert(NoChild:YhTM(fp q)p=false).
{ destruct(YhTM(fp q)p)eqn:B;[|reflexivity].
pose proof(Yc5(YhTM(fp q))_ _ _ _ C Rp B)as In;rewrite Sites in In;contradiction. }
pose proof(YaE _ _ _ _ Rp)as Pu.
clear - Step NoChild Pu.
destruct Step;cbn[YhTM]in NoChild;
try match type of NoChild with context[if ?c then _ else _]=>destruct c end;
try(rewrite YhTL in NoChild;rewrite ?Bool.orb_true_r in NoChild;discriminate NoChild);
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&_&NZ)end;cbn;lia.
Qed.

Example beacon_tail_entry_check:
fp YoU<>fp(Yh guestFn_process_unchecked_system_transaction) /\
YeZ(YhTM(fp(Yh guestFn_process_unchecked_system_transaction)))YoU=[].
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.

 
Theorem YhTO {F}(b f en:state 64 F):
mapped b ->Yyv YkN b en ->
reached YaV b(Yh guestFn_process_unchecked_system_transaction)f ->
Y2l YkN b YoU f en ->False.
Proof.
intros M C R(rv&mid&t&Ev&_&Cl&Rt&Rs).
assert(Cen:clock en=clock b-1)by(destruct C as(vs&body&ls&rt&_&_& ->);reflexivity).
destruct beacon_call_shape as(S&A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")YkN)YoU)b(Yh guestFn_process_unchecked_system_transaction)f)by(rewrite<-A,<-S;exact R).
destruct(Yg0s YkN YoU b f M R')as(e0&_&_&C0&W0).
assert(Ce0:clock e0=clock b-1)by(destruct C0 as(vs&body&ls&rt&_&_& ->);reflexivity).
assert(Fb:clock f<=clock b-1).
{ destruct W0 as[<-|(rv' &mid' &t' &Ev' &_&Cl' &_&Rs')];[lia|].
pose proof(YaE _ _ _ _ Rs');pose proof(evaluate_clock _ _ _ _ Ev');lia. }
pose proof(evaluate_clock _ _ _ _ Ev).
assert(Ct:code t=Yi).
{ rewrite(Yll _ _ _ _ Rt);exact(proj1 M). }
destruct beacon_tail_entry_check as(Ne&Sites).
pose proof(YhTN _ YoU t en _ Ne Sites Ct Rs eq_refl);lia.
Qed.
End Qc2x.

Module Qc2y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QG Qdw Qb5 QQ Qaj QJ QN QT Qab Qac QU Qai Qan QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb4j QbpM Qlr QTl Qc2x.
 
Theorem YhTP input ctxt s0 k b sys lower bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
Yyv YkN b sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YbP b bo arr pl rows n bs cell ->
w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\
Yl sys=Yl b/\Y7T sys bo arr pl rows n bs cell.
Proof.
intros D start At Pl Sys Frame Cut U P Prior Sp End.
destruct(Yh4Z input ctxt s0 k sys lower D Sys Cut U P)
as(b2&first&bo2&arr2&pl2&rows2&n2&bs2&At2&Body&Same&Which&J&W&Index&SIndex&Pairs&
hp&directory&parts&keybuf&SView&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
pose proof(YfG start b2 b(evaluate_decls_functions _ guestAst s0 D)At2 At)as ->.
destruct Prior as(Payload& (idx&Journal) &_&h&d&ps&rs&zs&kb&lo&_&_&_&_&_&KeyEnd&_).
pose proof Payload as(Bs&_&_&_&_&Row&Count).
destruct W as(Pl2&Bs2&_&_&_&_&Row2&Count2).
unfold Ya in Pl,Pl2;rewrite Pl in Pl2;injection Pl2 as Epl;subst pl2.
rewrite Bs in Bs2;injection Bs2 as Eb;subst bs2.
rewrite Row in Row2;injection Row2 as Er;subst rows2.
rewrite Count in Count2;injection Count2 as En;subst n2.
pose proof J as(h2&k2&l2&owner2&tab2&_&_&_&_&_&_&_&_& (N2&_&_&Fields2) &_).
pose proof Journal as(h1&k1&l1&owner1&tab1&_&_&_&_&_&_&_&_& (N1&_&_&Fields1) &_).
change(FLOOKUP(globals(Yl first))(strlit "bo")=Some(ValWord bo2))in N2.
rewrite Same in N2;change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo2))in N2.
rewrite N1 in N2;injection N2 as Ebo;subst bo2.
destruct(Fields2 56 arr2 ltac:(now left))as(_&_&A2).
destruct(Fields1 56 arr ltac:(now left))as(_&_&A1).
change(Yj(Yl first)bo 56=Word arr2)in A2;rewrite Same in A2.
change(Yj b bo 56=Word arr2)in A2;rewrite A1 in A2;injection A2 as Ea;subst arr2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct Which as[<-|Later];[|exfalso;exact(YhTO b first sys(path_mapped _ _ _ _ M At)Frame Body Later)].
split;[exact Body|split;[exact Same|]].
split.
- change(YeCN(Yl first)pl rows n bs);rewrite Same;exact Payload.
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell cell Sp End)(conj Buffer(conj KeyReg(conj SIndex(conj SView Pairs))))))).
Qed.
End Qc2y.

Module Qc2z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qge QaB Qir QbNU Qch QcX Qb0 QT Qah Qa3 QU QaV3 QbC Qau Qho QgU Qan Qdo Qbr Qaj QaXV QaXU Qg4 QaM Qb1W Qb1Q Qjp Qa1 Qcb Qea QaY Qbx QQ Qc5 Qab Qai QJ QaZ2 QaXT Qag QaS Qht QcD QN QG Qdb Qfg Qam QgR Qb1S Qd0 QaXw Qay Q7I Qav Qae Qhq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem world_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ys7 t ->
Y8 t/\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaJ(w2n hdr)(globals t) /\Yfzr t pl/\YKw t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YeF _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached YpT s Ys7 t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Yejf input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)At)
as(si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Ptr&Low&Cap) &Rows).
destruct(hash_payload_world input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)At)
as(ptr&val&_&_&Inp&_&_&Obj0&World).
unfold Ya in Inp;rewrite Input in Inp;injection Inp as<-.
rewrite Obj in Obj0;injection Obj0 as<-.
destruct(Ycs1 start s lower M Base Prior Saved At ltac:(pose proof(YaE _ _ _ _ To);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycs0 start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(Yl6 _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl4[seq_second;binding_tail;seq_second;seq_second]Ycrw _ _ _ _ _ Ys7 s b U(proj1 Ms)Al)
as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAw _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YQ _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb4 b Yc8 Yc7 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa3.Ybx(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa3.Ybx(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycrt b u(loc "hdr")(loc "bh")next fp sp Yc8 Yc7 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycrw Ycrv Ys7)by(exact(proj2(proj2 U))).
pose proof(YQ _ _ _ _ Hash Mb)as Mu.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yy t=Yy u)by(rewrite<-Mg;exact(Yf5 _ Ycrn _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)YpT _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YpT _ _ _(proj1 Ms)eq_refl To));auto|].
apply(YYt s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start Ym4 s ->
Y8 s/\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory s si=Word pl/\YaJ(w2n hdr)(globals s) /\Yfzr s pl/\YKw s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached Ys7 b Ym4 s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(world_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)V)
as((hp&fp&sp&Ptr&Order) &si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Hp&Low&High) &World&Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(Yl6 _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl4[seq_second;seq_second;seq_second] (Ykz "validate_header")_ _ _ _ _ Ym4 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:Ycrg entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycro entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ykz "validate_header")Ycrs Ym4)by(exact(proj2 U)).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf5 no_reads Yg5 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Ys7 _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)Ys7 _ _ _(proj1 Mb)eq_refl To));auto|].
apply(YYt b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.


Theorem world_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start Yoo out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory out si=Word pl/\YaJ(w2n hdr)(globals out) /\Yfzr out pl/\YKw out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&q&t& [= <-] &Edge&_& <-).
assert(Next:reached Ym4 s Yoo t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(world_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ Next);lia)Visit)
as((hp&fp&sp&P&O) &si&pl&hdr&Block&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &World&Rows).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YcyR start s Ym4 M(Yae _ _ _ D) (YGx _ _ D)eq_refl Visit)as(ws&HpW&W).
pose proof(Yejh input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsj start s M(Yae _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YJK,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbC _ _ _ _ _ Normal Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxh en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Normal)]]. }
pose proof(Ycug start en ws M At W)as Writes.
destruct(Ycsf en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Ym4 _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(Yejj input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)Ym4 _ _ _(proj1 Ms)eq_refl Next));auto|].
apply(YYt s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yy6 t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaJ(w2n hdr)(globals t) /\Yfzr t pl/\YKw t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(s&Site&Path).
pose proof(YdO _ _ _ _ _ Path)as At.
destruct(world_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ At);lia)Site)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &World&Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuk start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ At);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2j)Yoo s Yy6 t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2j(Ykz "execute_block")Yaul Yy6)by(exact(proj2(proj2 U))).
rewrite(Yl6 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr0 s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Yoo _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpB _(YsE _)_(YbJD _) (before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)Yoo _ _ _(proj1 Ms)eq_refl At));auto|].
apply(YYt s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock en ->
reached QG.entry_call start YiK en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory en si=Word pl/\YaJ(w2n hdr)(globals en) /\Yfzr en pl/\YKw en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(ProofBatch0075.Qb1W.timed_execute_caller start en M Root)as(c&Call&Time&G&Mem&_&S).
destruct(YeF _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(world_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&World&Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
split;[unfold Yfzr;rewrite G;exact World|].
apply(YYt c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qc2z.

Module Qc30.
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
Theorem output_payload_world input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->Yfzr out pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeF _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached YiK en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(world_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(YaE _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_&World&_).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(w& ->);destruct(YKK en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
exact World.
Qed.
Local Opaque evaluate Yi guestAst.

Theorem beacon_payload_world input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->Yfzr b pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeF _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YMB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
assert(T:lower<=clock out)by(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia).
assert(L:Ya out(strlit "pl")pl)by(unfold Ya in*;rewrite<-Keep;exact Pl).
destruct(output_payload_world input ctxt s0 k lower out pl D U P Visit T L)as(ws&W&End).
exists ws;rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)Yas out _ _(proj1(path_mapped _ _ _ _ M Visit))eq_refl(YdO _ _ _ _ _ Path))).
exact(conj W End).
Qed.

Lemma beacon_world_floor input ctxt s0 k b lower pl p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
reached YaV b p s ->Yfzr s pl.
Proof.
intros D start U P At Cut Pl Path.
destruct(beacon_payload_world input ctxt s0 k b lower pl D U P At Cut Pl)as(ws&W&End).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
exists ws;rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YaV b p s C eq_refl Path)).
exact(conj W End).
Qed.
End Qc30.

Module Qc31.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QTH Qbb8 Q0S QQ6 QbxT QH6 QbmC QbXs QbXr Qx2 QbVi QbXy Qar QT Qfb Qb3 Qan Qap QaF QbM QDW Q0y QaC QbI QaU Q7S Qbq Qk3 QaN QQ QbT QjE Qa8 Qab Qai Qcu QoU QJ QaV Qac Qag Qk5 Qaa QN QG Qaz Qkl Qav Qa6.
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

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhTQ input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yaj bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre en mid,evaluate(YdK(Yh f0),h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f0)h Ybn en ->
Yl7 en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->
Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcD s ev rec St)as Lo.
pose proof(YhJk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdK(Yh f0),h)=(result,pre) ->YaW result ->
Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->YrI pre t ev ->
Layout t/\Ycj t).
{ intros pre((Watch&_) &_)L Tail.
destruct(Yj9 s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YX7 start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaO _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfSm op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Yjb start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgST en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgSZ h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycj t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfSn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP L(YX9 t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgSf h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc31.

Module Qc32.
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
Import QaA QcM QbkH Qw3 Qx2 QEl Qar QrX QaC QkU Qme Qd5 Qmt Qbj QN Qaq Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Lemma YhTR {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall ws item,YaC x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yc0 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yc0 x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yis x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YkU x hp ws item Base Ready b len R)as(_&_&End).
unfold YB in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtL x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
destruct Cache as(_&_&_&q&o&f&w&L&Sep).
pose proof(Yc0 x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(YqN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YguW x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;
try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);
destruct(YcA x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YB in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qc32.

Module Qc33.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qo3 QbT1 Qb7z Qby3 Qhl Qc31 QaL Qbm Qmw Qbd3 Qbd2 Qbco Qbvd Qsf QbcP Q5h Qok Q0S QbYB QbcR Qbve QbmU Qbcp Qbcq Qbvf Q8t QbfH QH6 Q4o QbY1 Q82 Qbaz Qbvg QTC Qx2 QbVi Qbly QblO Qbvh Qbck Qbcz Qdg Qar QY QT Qb3 Qan QaJ QaX Qbh QbY QaF Qf5 Qaj QwN QaC Qpd Qbq Qk3 QQ QbP Qab QjZ Qai QoU QJ Qac Qag Qk5 QWI Qaa QN QG Qaz Qkl Qee Qav Qby2 Qc32 QbmB QbmL Qbdv QTH QfJ QcM QaV Qae Qad.
Import alignment.
Import Parameters.
Import QbSx Qbm9.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhTS op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)
Layout SP(stop&Hstop&Al&Lim).
destruct(YgyY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhKe start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhTQ s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcS input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgcP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgTO s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgT8 s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Y8j s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yer pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YoD en ev rec).
{ unfold YoD,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygdc en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yip pre en ev rec _(eq_sym(f_equal fst Data))
(Y6s s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgeF en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygyb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Yggd en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(YhTR start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygyu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End Qc33.

Module Qc34.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcM Qjg Qbd2 Qo3 Qby2 QbNV QhF Qb7z QTH Qby3 Q5h Qhl QbdC Qw3 QbdA Q0S QbbS QI0 Qc1N QQ6 Qbd9 QbfC QbfK Q8t Qbmj QM1 QbfM QbfO QbY1 QbNA Qx2 Qbcz Qtz QEl Qar QT Qb3 Qan QrP QaJ Qbh QbY QaF Qf5 QwN QaC Qpd Qbq Qk3 QQ QaL Qbm Qab Qai QJ QaV Qcd Qac Qag Qaa QN QdF QG Qaz Qkl Qav Qbk0 Q6d QfJ Qbmi QNP QbSx Qbm9.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YhTT op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->
w2n bs+80<=w2n log ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Yru msg tx s ->Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YG<=w2n pl ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)
Layout Good SP.
destruct(YgyY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfr input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhKe start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
YjM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjZ bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhQC s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact E).
assert(Flow:YaW(@None(result 64)))by exact Logic.I.
pose proof(YNF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgeZ s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygjy s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgeW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgeU s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(Yga1 s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTW s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Y8j s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ AtEn))as Clock.
assert(Aen:Y8 en).
{ refine(Yv4 input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yy en=Yy pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yer pre en ev rec Same Stack)as St.
pose proof(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6s s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y3R pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(YZq s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YzY en).
{ refine(Y2X _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YX3 h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygju pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YXM h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(proj1 Prefix)as PreCache.
destruct(Yk2 pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(YqH pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(YgzZ pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys
input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling
Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready&Band).
assert(PlacedMid:Ycd mid ws bs).
{ apply(Yhb pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:Ynb s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(YgzR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YgzY pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct(live_cache_unique pre ws item w q PreCache(proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End Qc34.

Module Qc35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qo3 QbT1 Qhl QDf QvS QbgZ Q8t QbjQ Qx2 Qar QT QT7 Qan Qxs QcA QaJ QaF QaC Qpd QQ QaL Qai QJ Qaa QN QG Qaz Qd0.
Import Qcu QbSx Qbm9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem YhTU input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yee=Some(ValWord kb) ->
Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
G t/\Ycj t/\Live t/\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyf in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(Ygsn input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(Gt&StackT&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
- destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,items;exact State|exact Bound].
- exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc35.

Module Qc36.
Import QlK QcB QdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qo3 Qbja QbT1 Qbju Qbb8 Qhl QDf QvS QbgZ Q8t QbYu Qx2 Qar QT QT7 Qan Qxs QcA QaJ QZ QaF QaC Qpd QQ QaL Qai QJ Qaa QN QG Qaz Qd0.
Import Qcu QbSx Qbm9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem YhTV input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n pl ->Ybc start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yee=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yey bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
G t/\Ycj t/\Live t/\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Target Layout.
pose proof(Ykc input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyf in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(Yj9 s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YKi ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(proj1(proj2 Target))as Marks.
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&K&Place).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct K as[K0|K0].
- destruct(Ygth input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)
as(Gt&StackT&new&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
- destruct(Ygt5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)
as(Gt&StackT&new&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc36.
