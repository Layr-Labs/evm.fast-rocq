From Candidate Require Import ProofBatch0063 ProofBatch0081 ProofBatch0106 ProofBatch0095 ProofBatch0078 ProofBatch0080 ProofBatch0100 ProofBatch0109 ProofBatch0097 ProofBatch0090 ProofBatch0006 ProofBatch0035 ProofBatch0026 ProofBatch0034 ProofBatch0019 ProofBatch0018 ProofBatch0014 ProofBatch0023 ProofBatch0054 ProofBatch0000 ProofBatch0057 ProofBatch0007 ProofBatch0002 ProofBatch0043 ProofBatch0084 ProofBatch0022 ProofBatch0108 ProofBatch0021 ProofBatch0073 ProofBatch0091 ProofBatch0082 ProofBatch0055 ProofBatch0040 ProofBatch0047 ProofBatch0077 ProofBatch0086 ProofBatch0036 ProofBatch0011 ProofBatch0037 ProofBatch0046 ProofBatch0003 ProofBatch0098 ProofBatch0101 ProofBatch0067 ProofBatch0103 ProofBatch0092 ProofBatch0010 ProofBatch0058 ProofBatch0004 ProofBatch0056 ProofBatch0062 ProofBatch0083 ProofBatch0009 ProofBatch0024 ProofBatch0012 ProofBatch0045 ProofBatch0032 ProofBatch0013 ProofBatch0089 ProofBatch0085 ProofBatch0093 ProofBatch0071 ProofBatch0072 ProofBatch0025 ProofBatch0044 ProofBatch0039 ProofBatch0075 ProofBatch0102 ProofBatch0066 ProofBatch0096 ProofBatch0069 ProofBatch0094 ProofBatch0076 ProofBatch0088 ProofBatch0001 ProofBatch0005 ProofBatch0099 ProofBatch0107 ProofBatch0064 ProofBatch0070 ProofBatch0049 ProofBatch0059 ProofBatch0028 ProofBatch0105 ProofBatch0104.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qbz5.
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
Import Qqn QSf QbrY QbXN Qp6 Qwc Qbfy Qqz Qbz0 Qbz1 Qbz3 Q8Z QU6 Qdb QY Qhr Qcv QhU QmY QcW FrameIterationWork Qba QfQ QbV QaD Qa1 QQ Qce QJ Qac Qby QXS QN Qa8.
Import QbvB QbvA Qbz4.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhMI(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->Yvp start x bs tx msg fence first ->YrF x ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Ylj en p r/\YCr bs pl rows n bo arr tx log buf msg fence first en/\
(exists rv,result=panSem.Return rv) /\YW6 en z p/\Ycu z p r/\
YyC en((p,r)::tail) /\(forall q pr,List.In(q,pr)tail ->YhMG en z q)) ->YhMB x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Ord Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
2:{ destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_intror(ex_intro _ exn eq_refl)))as(_&_& (rv&Bad) &_);discriminate Bad. }
pose proof(Credit mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Exit&_).
destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Room&Entry&_&Slots&PacketZ&AllEn&Keep).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1&R1&Sp).
pose proof Current as(C2&R2&Sp2).
rewrite C1 in C2;injection C2 as<-;rewrite R1 in R2;injection R2 as<-.
pose proof(YlC _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as<- <- <-.
assert(Older:YyC y tail).
{ change(YyC(Yl y)tail);rewrite End,Back.
exact(YhMH start x en z child rec p r tail kind m bs tx msg fence first rv(proj1 Full)Parent Me Call Exit AllEn Keep). }
assert(Packet:Ycu y p r).
{ change(Ycu(Yl y)p r);rewrite End,Back;exact PacketZ. }
pose proof(YhFf x rec p r kind m(proj2(Ord child rec _ Current)child rec(or_introl eq_refl))
(proj1(proj2 Parent))(proj1(proj2(proj2 Parent))))as Mark.
pose proof(YhMF start x en z child rec p r kind m tail rv bs pl rows n bo arr tx log buf msg fence first(proj1 Full)Parent Protection Entry Room Me Call(proj1 Exit) (proj1(proj2 Exit))Mark Slots)as Shape.
assert(Post:Ya5 y p r/\Yuw y p r/\exists l,YCH y p r l/\Yj y p 88=panSem.Word l).
{ change(Ya5(Yl y)p r/\Yuw(Yl y)p r/\
exists l,YCH(Yl y)p r l/\Yj(Yl y)p 88=panSem.Word l).
rewrite End,Back;exact Shape. }
destruct Post as(St&Ex&L).
exact(conj St(conj Ex(conj Packet(conj Older L)))).
Qed.
End Cleanup.
End Qbz5.
Module Qbz6.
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
Import QbNs Qbas Q96 Qbar Qar Qa2 QU QmG QBg Qr8 QbQG Qn9 Qap QfQ QnW QaD QkZ QRV Qd6 QQ QVl Qb9 QeN Qbh QN Qaq Qas Qb9k.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YhMJ {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->Yaw(YcJ x parent)r) ->packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya8 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Theorem YhMK {F}(x s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo p:let builder:=BuilderKeyBuffer buf in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yee s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycr s bs tx msg fence first[(parent,previous)] ->Ycu s parent previous ->YIT s parent bs pl rows n bo arr tx log builder msg fence first ->YuC s parent fence ->w2n log+YJ<=w2n tx ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->evaluate(Ydb,s)=(None,t) ->packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Current Older E.
destruct(YK9 s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Current)as(L0&R0&A0).
destruct(YK9 x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Older)as(L1&R1&A1).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 L1 R0 R1)as(L&Rows&Sub).
assert(RowAway:forall r,List.In r L ->Yaw(YcJ s parent)r)by(intros r I;exact(A0 r(proj1(Sub r I)))).
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(hp&old&fresh&warm&Lay&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgXr s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf8Q s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbI k _(Ybx k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yaw(YcJ s parent)r ->forall b len a,YZ r b len ->YB b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YB in Cell;split;[lia|].
intros base0 k Alloc;pose proof(Away base0 k b len Alloc Seg)as Clear;unfold YV in Clear;lia. }
refine(YhMJ x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r I;exact(A1 r(proj2(Sub r I))). }
refine(YgXs s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
*apply Early;unfold YB in B;lia.
*apply Early;unfold YB in T;lia.
*apply LK;right;right;now left.
*apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(Ycw s hp _ _ _ _ Rep Base Wide b len S)))).
*apply Early;unfold YB in J;lia.
Qed.
End Qbz6.
Module Qbz7.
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
Import Qbao Qb4M Qbz6 QDN Qyq QbVp Qar QhF Qb5 QGi QT QU Quw Qr8 QbQG Qap QaD QQ Qrq Qac QN Qae Qbo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Storage.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation frozen:=(fun x s:state 64 F=>fun p=>packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
Lemma YhML(x s t:state 64 F)p hp top:table_heap_frame s t hp top ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->frozen x s p ->frozen x t p.
Proof.
intros Frame Keys Live.
destruct(YK9 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&Rows&Sep).
exact(YhMJ x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(YwG s t hp top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Rows Frame Keys Before After)Sep).
Qed.
Lemma frozen_frame(x s t:state 64 F)p:Yl t=Yl s ->frozen x s p ->frozen x t p.
Proof.
intros Frame Live.
destruct(YK9 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&Rows&Sep).
exact(YhMJ x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(YcN s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Before After Frame Rows)Sep).
Qed.
Lemma YhMM(x s t:state 64 F)child bound account storage p:mapped s ->Ya s(strlit "child")child ->YH child ->YeV s bound child account storage ->Ybg s child msg ->evaluate(Yh0,s)=(None,t) ->frozen x s p ->frozen x t p.
Proof.
intros M Ch Fr Access Links Call Live.
destruct(YK9 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&R0&Sep).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yi guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVZ s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yiv s en bound child account storage eq_refl Access)as Ra.
assert(R1:Ybw en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L)by exact(YcN s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
refine(YhMJ x(set_locals(locals s)last)p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ Sep).
refine(YcN last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(YgXm en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body).
Qed.
Lemma YhMN(x s t:state 64 F)p:memaddrs t=memaddrs s ->be t=be s ->
(forall key,List.In key storage_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->frozen x s p ->frozen x t p.
Proof.
intros D B G W Live.
pose proof Live as(_& (_&_&_&_&_&_& (h&_&_&_&H&A&Cap&_) &_) &_).
refine(YhML x s t p h h _ _ Live).
- constructor;[exact H|unfold Yo;rewrite G by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|apply G;cbn;tauto|apply G;cbn;tauto|exact D|exact B|].
intros;apply W;change(w2n h<=scratchStart)in Cap;lia.
- intros k I;apply G;cbn in I|-*;tauto.
Qed.
End Storage.
End Qbz7.
Module Qbz8.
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
Import Qei Qgk QY QT QyS QTn QBr Qv3 Qap QakK QkM Qqe QaF QnW QaU QaZ QQ QTD QXc QxF Qad6 QdZ Qrq QRG QvL Qce QJ QbDZ Qkz QN QQ4 Qad QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbbU Qbwz Qbz7 Q8Z QbiE QbVp Qar QY QyS Qa2 Q7a QBr Qv3 QbQG QZ Qap QaF QnW QaD Qbn QQ QxF Qrq Qce QN QEL QbbT QQ4 Qbz1 Qzh Qa8 Qac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YbJL(s u t:S)ev:
(forall i,i=8 \/i=88 \/i=232 ->Yj u ev i=Yj s ev i) ->YW6 u t ev ->YW6 s t ev.
Proof. intros Keep(H&Z);split;[intros i I;rewrite H,Keep by exact I;reflexivity|exact Z]. Qed.
Lemma YhMO {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ix Zero Run.
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros i I;unfold Yj;set(a:=(ev+n2w i)%w).
assert(Above:w2n ev<=w2n a)by(unfold a;rewrite frame_offset by(first[exact Fr|lia]);lia).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;unfold a in Eq;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdgB s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yz<=w2n ev)in Low;lia|exact Sep].
Qed.
Theorem YhMP(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yiw s ev ->r=None/\YW6 s t ev.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YQ _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YhMO s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yiw u ev)by(unfold Yiw,Ybj in*;rewrite !Keep by auto;exact Fit).
assert(Paid:r=None/\globals t=globals u/\YW6 u t ev).
{ destruct Q as[->| ->].
- exact(YhMD u t[YYb 0]ev rec r Mu Fr(proj1 Iu)Fu Push Flow).
- exact(YhMD u t[YYb 1]ev rec r Mu Fr(proj1 Iu)Fu Push Flow). }
split;[exact(proj1 Paid)|exact(YbJL s u t ev(fun i J=>Keep i ltac:(tauto))(proj2(proj2 Paid)))].
Qed.
Theorem creation_result_slots(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\YW6 s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
destruct(YhMD x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Push Flow)as(E&_&Z).
split;[exact E|].
change(YW6 s(Yl t)ev);rewrite End.
refine(YbJL s x z ev _ Z).
intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia.
Qed.
End Qbz8.
Module Qbz9.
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
Import QblR Q6P Qwc QbQv Qqz Qblf Qbwu Qbz1 Qbz8 Q8Z Q96 QbP Qar Qb5 QY QU QBr Qv3 QmG QcZ QZ Qap QfQ QbV QaF QbK QnW QaD QoT QRV QQ QJE QNY QxF Qrq Qb9u QaE QVl Qac QoF QeN QN Qdv Qat Qd3 QUG.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhMQ(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjF,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YW6 s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(YgxH s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
destruct(YhMP c v Yz4 parent previous o bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR&Done).
split;[exact NoneR|refine(YbJL s c v parent _ Done)].
pose proof(YQ _ _ _ _ Roll Mu)as Ma.
pose proof(YLS a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros j J;unfold Yj;rewrite Keep.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhMR(u c:S)child parent previous:let builder:=BuilderKeyBuffer buf in
YH parent ->mapped u ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,c) ->forall i,i=8 \/i=88 \/i=232 ->Yj c parent i=Yj u parent i.
Proof.
intros builder Fr Mu Above Ch Iu Cu Pu Logs Fu Succ.
assert(Site:Qb9u.Yf8x u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(Yg0r u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf8y u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&_&_&Fields&_).
pose proof(proj1 L)as(H&Al&Max&_).
destruct(YhIt u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ)as(_&l&Sl&Sc&_).
intros i[->|[->| ->]];[apply Fields;cbn;tauto|congruence|apply Fields;cbn;tauto].
Qed.
Theorem accounting_slots(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaM x child rec((parent,previous)::rest) ->Yka x s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YW6 s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(YgxG start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YhMQ s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(YgxI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YhMP c v Yue parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR&Done).
split;[exact NoneR|refine(YbJL s c v parent _ Done)].
intros i I;rewrite(YhMR u c child parent previous Fr Mu Above Ch Iu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ i I).
unfold Yj;now rewrite Mem.
Qed.
End Return.
End Qbz9.
Module QbzA.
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
Import QG1 Qa2 Qv3 QZ Qap QbU QfQ QbDC Qbt QaF QQ Q5S QJ QN QQ3 Qae QbX.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhMS(x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yw0 x scratchStart(w2n rec) ->evaluate(Yso,x)=(None,s) ->evaluate(Yi6,s)=(r,t) ->Ycu x ev rec ->Ycu t ev rec.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YQ _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Ydfz x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK1:FLOOKUP(globals s)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr")).
{ exact(YbI _ _(Ybx(strlit "heap_ptr")8)Yso
ltac:(vm_compute;reflexivity)x s _(proj1 Mx)Copy). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbI _ _(Ybx(strlit "heap_ptr")8)Yi6
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(Yns x t ev rec Gi(eq_trans Dom Dx)_ _).
- intros low(h&Ph&B);exists h;split;[unfold Yo;rewrite HK2,HK1;exact Ph|exact B].
- pose proof Gi as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros a A;rewrite HK.
+apply K;destruct(YfAo x ev rec hp a(YeM _ _ _ Gi)Fe H A);lia.
+destruct(YfSY x ev rec hp a(YeM _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End QbzA.
Module QbzB.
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
Import Qb6 Qn9 QaR QN Qaq.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhMT(s:S)parent bs tx msg fence first q:Prop:=exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\w2n msg+176<=w2n b/\YB b len q/\
forall d k,YcJ s parent d k ->w2n b+len<=w2n d.
Definition YhMU(s t:S)parent bs tx msg fence first:Prop:=forall q,YhMT s parent bs tx msg fence first q ->memory t q=memory s q.
Lemma YhMV(s:S)parent bs tx msg fence first q:YhMT s parent bs tx msg fence first q ->w2n q+8<=scratchStart.
Proof.
intros(owns&b&len& (h&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)
&Held&_& (Lo&Hi) &_).
destruct(Bounds b len Held)as(_&_&Limit);change(w2n h<=scratchStart)in Max;lia.
Qed.
Lemma YhMW(s u t:S)parent bs tx msg fence first:Yb8 s u bs tx msg fence first ->
(forall b len,YcJ u parent b len ->YcJ s parent b len) ->YhMU s u parent bs tx msg fence first ->YhMU u t parent bs tx msg fence first ->YhMU s t parent bs tx msg fence first.
Proof.
intros Pass Back First Second q Old.
rewrite<-(First q Old);apply Second.
destruct Old as(owns&b&len&R&Held&High&Cell&Gap).
exists owns,b,len;split;[exact(Pass owns R)|split;[exact Held|split;[exact High|split;[exact Cell|]]]].
intros d k A;exact(Gap d k(Back d k A)).
Qed.
End QbzB.
Module QbzC.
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
Import Qv3 QZ Qap QbU Qbt QaF QQ QJ QN QQ3 QbX.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhMX(s t:S)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yi6,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
intros;apply HK;lia.
Qed.
Lemma YhMY(x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yw0 x scratchStart(w2n rec) ->evaluate(Yso,x)=(None,s) ->evaluate(Yi6,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory x a.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YQ _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Ydfz x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
intros a Low;rewrite(YhMX s t ev r M Fe Ev Run a Low);apply K;now left.
Qed.
End QbzC.
Module QbzD.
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
Import Qbz1 QY QyS Qag QU Qcc Qcv Qpz Qv3 QmG QZ Qap QbU Qbt QaF QJv QQ QxF Qrq QJ QN Qy7 QQ3 QbX QcJ QfQ QbzA QbzB QbzC.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma slots_after(base0 x t:S)ev:YW6 base0 x ev ->
(forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yj t ev i=Yj x ev i) ->YW6 base0 t ev.
Proof.
intros(K&h&c&H&C&L)Keep;split.
- intros i I;rewrite Keep by tauto;apply K;exact I.
- exists h,c;rewrite !Keep by auto;auto.
Qed.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhMZ(base0 x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yw0 x scratchStart(w2n rec) ->evaluate(Yso,x)=(None,s) ->evaluate(Yi6,s)=(r,t) ->YW6 base0 x ev ->YW6 base0 t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YQ _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Ydfz x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
refine(slots_after base0 x t ev Gi _).
intros i I;unfold Yj;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
Lemma YhMa(en s last:S)result parent prev kind bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcv.finish_body en Yd5 s ->YH parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(forall p v,(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->Yw0 v scratchStart(w2n prev)) ->
(forall p v o,(p=YjF \/p=Yld) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YW6 en v parent/\Ycu v parent prev/\YhMU en v parent bs tx msg fence first) ->
(exists rv,result=panSem.Return rv) /\YW6 en last parent/\Ycu last parent prev/\YhMU en last parent bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjF \/p=Yld) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjF;now split;[left|].
- exists Yld;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
pose proof(proj1(Account p u _ Which Arm Flow))as Bad;discriminate Bad.
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
destruct(Account p u None Which Arm(or_introl eq_refl))as(_&Slots&Packet&Keep).
split;[now exists rv|split].
2:{ split.
2:{ intros q Old;rewrite(YhMY u t last parent prev _(YQ _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release(q:word 64) (YhMV en parent bs tx msg fence first q Old)).
exact(Keep q Old). }
exact(YhMS u t last parent prev _(YQ _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release Packet). }
exact(YhMZ en u t last parent prev _(YQ _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release Slots).
Qed.
End QbzD.
Module QbzE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG1 Qei Qqn QSf Qbz1 QY QT QZ Qap QfQ QaF QaZ QQ QdH QdZ QwS Q5S Qce QJ Qzh Qkz QN Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YFQ(s:S)ev rec:=exists l,Yj s ev 88=panSem.Word l/\YCH s ev rec l.
Lemma push_full(s t:S)ev rec rv:mapped s ->YH ev ->YF s ev ->Ygu s ev ->Yiw s ev ->YFQ s ev rec ->Ycu s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->Ycu t ev rec.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit(l&Slot&Place)Full Width Run.
unfold Yiw,Ybj in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YdhB s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(YeM s ev rec Full)as Pair.
refine(Yns s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low;rewrite G;auto.
- intros a Own.
apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+assert(Apart:(forall q,Yj s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YRQ s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold YlI;lia.
+destruct(YfAo s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
intro Eq;subst a;destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Pf.
rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhMb(s t:S)args ev rec r:mapped s ->YH ev ->Ya5 s ev rec ->Yiw s ev ->YFQ s ev rec ->Ycu s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ycu t ev rec.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Place Full Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
pose proof(push_full en z ev rec _ M Fr Ev Stack Bank Place Full Width Body)as Post.
refine(Yns z _ ev rec Post eq_refl _ _);intros;assumption||reflexivity.
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
End QbzE.
Module QbzF.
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
Import QG1 QbbU Qbz8 QbzE Q8Z QbiE Qar QO6 QY QyS QTn QBr Qv3 QZ Qap QakK QfQ QbDC QaF QnW QQ QTD QXc QxF Qrq Qs5 QRG Qce Qac Qzh QbDZ QN Qa8 QbbT Qae QQ4 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhMc(s t:S)ev rec:
(forall i,i=8 \/i=88 \/i=232 ->Yj t ev i=Yj s ev i) ->YFQ s ev rec ->YFQ t ev rec.
Proof.
intros Keep(l&Slot&Pl);exists l;split;[rewrite Keep by auto;exact Slot|].
intros base cap;rewrite !Keep by auto;apply Pl.
Qed.
Lemma YhMd(s:S)ev rec hp a:Ycu s ev rec ->YH ev ->Yo s hp ->Yed s ev a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w.
Proof.
intros F Fr Hp A j J Eq;subst a.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct(YfSY s ev rec hp _(YeM _ _ _ F)Fr Hp A)as[E|[E|E]];try apply(f_equal w2n)in E;cbn in J;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhMe(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->Ycu s ev rec ->Ycu t ev rec.
Proof.
intros M Fr Ix Zero Run.
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intro Full.
refine(Yns s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low(h&Ph&B);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists top;split;[exact Hst|lia].
- intros a Own.
pose proof(YhMd s ev rec hp a Full Fr Ptr Own)as Sep.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
+destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
+pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdgB s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[|exact Sep].
destruct(YyH s ev rec hp a(YeM _ _ _ Full)Fr Ptr Own)as[H|[H|[->| ->]]].
*now left.
*right;change scratchStart with(w2n Yz)in H;lia.
*right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz<=w2n ev)in Low;lia.
*right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz<=w2n ev)in Low;lia.
Qed.
Theorem YhMf(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yiw s ev ->YFQ s ev rec ->Ycu s ev rec ->Ycu t ev rec.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YQ _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YhMO s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yiw u ev)by(unfold Yiw,Ybj in*;rewrite !Keep by auto;exact Fit).
intros Log Full.
pose proof(YhMc s u ev rec(fun i J=>Keep i ltac:(tauto))Log)as L.
pose proof(YhMe s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData Full)as F.
destruct Q as[->| ->].
- exact(YhMb u t[YYb 0]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
- exact(YhMb u t[YYb 1]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
Qed.
Theorem YhMg(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YFQ s ev rec ->Ycu s ev rec ->Ycu t ev rec.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros Log Full.
assert(Lx:YFQ x ev rec).
{ refine(YhMc s x ev rec _ Log);intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia. }
assert(Fx:Ycu x ev rec).
{ pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yns s x ev rec Full Dx _ _);[intros low;rewrite G;auto|].
intros a A;exact(Clear a(YhMd s ev rec hp a Full Fr H A)). }
change(Ycu(Yl t)ev rec);rewrite End.
exact(YhMb x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Lx Fx Push Flow).
Qed.
End QbzF.
Module QbzG.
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
Import QG1 Qa2 Qv3 QZ Qap QbU QfQ QbDC Qbt QaF QQ QJ QN Qae QbX.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhMh(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->evaluate(Yi6,s)=(r,t) ->Ycu s ev rec ->Ycu t ev rec.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbI _ _(Ybx(strlit "heap_ptr")8)Yi6
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(Yns s t ev rec Gi Dom _ _).
- intros low(h&Ph&B);exists h;split;[unfold Yo;rewrite HK2;exact Ph|exact B].
- pose proof Gi as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros a A;apply HK.
destruct(YfSY s ev rec hp a(YeM _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End QbzG.
Module QbzH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaMd QT Qag QU Qcc QmG Qap QfQ QaF QV7 Qds QQ Qab Qaf Qb9m QJ Qbu Qac Qah Qkx Qlk QaMW QN QaQ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
 
Lemma YhMi {F}(x y:state 64 F)parent prev:mapped x ->mapped y ->Yy y=Yy x ->Ycu x parent prev ->Ycu y parent prev.
Proof.
intros M N Data Full.
refine(Yns x y parent prev Full(Yz6 x y M N)_ _).
- intros low;rewrite(f_equal snd Data:globals y=globals x);auto.
- intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.
Theorem YhMj {F}(start s t:state 64 F)parent prev hp:mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->reached Ydb start Yp2 s ->Ycu s parent prev ->evaluate(Yp2,s)=(None,t) ->Ycu t parent prev.
Proof.
intros M Fr Ev Hp Limit At Initial Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(I:=fun u:state 64 F=>forall x:state 64 F,mapped x ->Yy x=Yy u ->Ycu x parent prev).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->I x ->I y).
{ intros x y Data Old a Ma E;apply Old;[exact Ma|now rewrite E]. }
refine(YbMj Ydb start I Yaah YOS Same eq_refl _ s None t At _ Run Logic.I t(YQ _ _ _ _ Run Ms)eq_refl).
2:{ intros a Ma E;exact(YhMi s a parent prev Ms Ma E Initial). }
unfold YOS,Yaag;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site Before Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yi guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydb start(Yi guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf8W start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YfAP en z parent prev entry cursor rv(Before en Mx eq_refl)Mx Fr H Hi Earg Lg Body)as Post.
intros a Ma E;exact(YhMi z a parent prev(YQ _ _ _ _ Body Mx)Ma E Post).
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Ynd 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCt F _ Yy(fun _=>false)_ _ _ x z r(YP _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QbzH.
Module QbzI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qmf QOd QaB QbzH QaMd QY QpU QT Qag Q87 Qcc QmG QZ Qap QfQ Qak QbDC QaF Qds QQ Qab QaE QqQ Qaf QJ Qah Qby Q3X Qlk QN Qat QaQ Qb9k QhO Qae Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match YvD with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Lemma YhMk(start s t:S)parent previous hp rv:mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->reached Ydb start YUJ s ->Yo s hp ->aligned 3 hp ->Ycu s parent previous ->evaluate(YUJ,s)=(Some(panSem.Return rv),t) ->Ycu t parent previous.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YfSd _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&A1&B1&Me1&G1&D1&E1).
destruct(YfSd _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&A2&B2&Me2&G2&D2&E2).
destruct(YfSd _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&A3&B3&Me3&G3&D3&E3).
destruct(YfSd _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&A4&B4&Me4&G4&D4&E4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yp2 YvD,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydb start(Seq Yp2 YvD)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(Ydv Yp2 YvD _ _ _ ltac:(intros a b v E;exact(YfT Yp2 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcO _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL8 _ _ _ _ _ _(YdC mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaD union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Ypj in End;subst u4.
destruct(YaL YI union_site b)as(j&W).
destruct(YCf _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yh(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yi guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YP _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydb start(Yi guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf9s start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yj en parent 136=panSem.Word dst).
{ unfold Yj;rewrite Eq,Mem;apply Qby.loaded_word. }
assert(Fe:Ycu entry parent previous).
{ refine(Yns s entry parent previous Full eq_refl _ _);intros;assumption||reflexivity. }
pose proof(YhMj start entry mid parent previous hp M Fr Ev Hp Hi ALoop Fe Loop)as Pmid.
destruct(Yf8P Yp2 entry mid hp None ltac:(vm_compute;reflexivity)Men H Al Hi Loop Logic.I)as(cursor&Ptr&Align&Span).
assert(Fen:Ycu en parent previous).
{ refine(Yns mid en parent previous Pmid De _ _).
- intros low;rewrite Ge;auto.
- intros a Own;apply Cell.
destruct(YfSY mid parent previous cursor a(YeM _ _ _ Pmid)Fr Ptr Own)as[->|[->|Low]].
+intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+intro Eq0;subst a;pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M AUbody)as Me.
pose proof(YfAb en fin parent previous dst val Me Fr D Target Fen Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
refine(YhMi fin t parent previous(YQ _ _ _ _ Body Me) (YQ _ _ _ _ Run Mu)_ Post).
unfold Yy;now rewrite Mt,Gt.
Qed.
End QbzI.
Module QbzJ.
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
Import Qmf QbzH QbzI QsL QY QT QU QmG QZ Qap QfQ QbDC QQ Qs5 Qab QaE Qbl QJ Qah QaS Q3X Qaa QN Qy7 Qat QbDD QLT QhO Qae Qbf Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhMl(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yo s hp0 ->w2n hp0<=w2n Yz ->aligned 3 hp0 ->Ycu s parent prec ->evaluate(Ydb,s)=(None,t) ->Ycu t parent prec.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbNa Ydb s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaL YI Ydb s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=Yax0 s child)in*;change(evaluate(Yi guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,Yax0;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfSb en z parent child rv(proj1 Me)Evc Chc Sep)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycg en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yn _ _ _ _ _ _ Visit At)as Au.
destruct(YfST s u parent child YUJ(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep&G&_&_).
pose proof(YbD _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.
pose proof Fr as(Pf&_&_);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YAZ parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YAZ parent(parent+n2w 136)%w/\YAZ parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals u))by(intros low Lw;unfold YaJ in*;rewrite G;exact Lw).
assert(KO:forall a,Yed s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YfSY s parent prec hp0 a(YeM _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(Yns s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yo u hp0)by(unfold Yo;rewrite G;exact H0).
pose proof(YhMk s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as Post.
refine(YhMi last _ parent prec(YQ _ _ _ _ Cut(path_mapped _ _ _ _ Ms Au)) (YQ _ _ _ _ Run Ms)_ Post).
unfold Yy;cbn[set_locals memory globals];rewrite Mz,Gz;reflexivity.
Qed.
End QbzJ.
Module QbzK.
Import asm.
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
Import QaA QbbU Qbwz Q8Z QbiE Qar QhF Qb5 QGi QY QT QyS Q2P QU Quw Q7a QBr Qv3 QZ Qap QaF QnW Qbn QQ QxF Qrq QbDE QaE Qce QaI Qm3 QaR QN Qaq Qat QEL QbbT Qae QQ4 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhMm(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a h,Yo s h ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhJ4 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj(Yzh p)u t ev rec 1 r(Ydgo p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
intros a h H Bound.
destruct Step as[Ptr _ _ Span _ _ _ _ Older].
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
change(w2n Yz)with scratchStart in Span.
rewrite(Keep a ltac:(lia));exact(Older a Bound).
Qed.
Theorem YhMn(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
Lemma YhMo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YeV s bound child account storage ->Ybg s child msg ->evaluate(Yh0,s)=(None,t) ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall owns,Y7 s bs tx msg fence first owns ->forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call L owns Rt b len a Held Cell.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yi guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVZ s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaL YI(Yi guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YqH s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfSc en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yiv s en bound child account storage eq_refl Access)Links(Yi0 s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End QbzK.
Module QbzL.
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
Import QbwT Qwc Qbz9 QbzD Qbz1 Qbz8 Q8Z QbiE QbNo Q96 Qar QY QyS Qag QU QBr QUT Qcc Qcv Qpz Qv3 QmG QZ Qap QbU QfQ Qbt QaF QnW QJv QQ Qrq QVl QJ Qac QeN QN Q8W QbbT QcJ QbzE QbzF QbzG QbzJ QRV QbzB QbzC QbzK Qbar Qaq Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhMp(en s last:S)result parent prev child empty bs tx msg fence first(Q:word 64->Prop):mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcv.finish_body en Yd5 s ->YH parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=YjF) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzs)) ->reached Qcv.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YW6 en v parent/\Ycu v parent prev/\(forall q,YhMT en parent bs tx msg fence first q ->Q q ->memory v q=memory en q)) ->
(exists rv,result=panSem.Return rv) /\YW6 en last parent/\Ycu last parent prev/\(forall q,YhMT en parent bs tx msg fence first q ->Q q ->memory last q=memory en q).
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhI6 Qcv.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as(E0&Live&Packet&Keep).
destruct Cases as[(-> &Release&rv&Return)|(E& -> &_)];[|congruence].
split;[now exists rv|].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YQ _ _ _ _ Run M)as Mt.
split;[refine(slots_after en v last parent Live _)|].
2:{ split.
2:{ intros q Old Sel;rewrite(YhMX t last parent _ Mt Fr Ev Release q(YhMV en parent bs tx msg fence first q Old)).
rewrite(f_equal memory Frame:memory t=memory v);exact(Keep q Old Sel). }
refine(YhMh t last parent prev _ Mt Fr Ev Release _).
change(Ycu(Yl t)parent prev);rewrite Frame;exact Packet. }
intros i I;unfold Yj;rewrite<-(f_equal memory Frame:memory t=memory v).
refine(Yg3 Yi6 t _(proj1 Mt)_(Yi6,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yax8 as(Calls&Glob&Checked).
apply(YBO _ _ _ _ _ _(proj1 Mt)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Checked).
intros j[<-|[]]Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YhMq(head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ylj u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Yzs,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YFQ u parent previous ->o=None/\YW6 u v parent/\Ycu v parent previous/\YhMU u v parent bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YpG Ydb YIH _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YAi;cbn in Hit|- *;tauto. }
pose proof(YQ _ _ _ _ Succ Mu)as Mc.
intro L.
pose proof(YhMR bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu Logs Fu Succ)as S0.
destruct(creation_result_slots c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok)as(E&End).
split;[exact E|split;[exact(YbJL u c v parent S0 End)|]].
split.
2:{ intros q Old.
rewrite(YhMn c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok q(YhMV u parent bs tx msg fence first q Old)).
destruct Old as(owns&b&len& (h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)
&Held&_& (Lo&Hi) &BeforeParent).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(H&_).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Bounds b len Held)as(_&_&Limit).
refine(YgXr u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm Lay Succ q _).
right;split;[lia|];intros d k Alloc;left;specialize(BeforeParent d k Alloc);lia. }
refine(YhMg c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok(YhMc u c parent previous S0 L)_).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(H&Al&Max&_).
exact(YhMl u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End QbzL.
Module QbzM.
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
Import QaA QG1 QO6 QhF Qb5 QGi QT Q2P Qa2 QU Quw QZ Qap QfQ QQ Qrq QbDE QaE QeN Qkk QaI Qm3 QN Qat Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Lemma YhMr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YeV s bound child account storage ->Ybg s child msg ->evaluate(Yh0,s)=(None,t) ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall p r,YH p ->Ycu s p r ->Ycr s bs tx msg fence first[(p,r)] ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ycu t p r.
Proof.
intros M Ch Fr Access Links Call L p r Fp Full(owns&Rt&Res)High.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
assert(Heap:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbI _ _(Ybx(strlit "heap_ptr")10)Yh0
ltac:(vm_compute;reflexivity)s t _(proj1 M)Call). }
refine(Yns s t p r Full(proj1(evaluate_invariants _ _ _ _ Call))_ _).
- intros low(h&Ph&B);exists h;split;[unfold Yo;rewrite Heap;exact Ph|exact B].
- intros a Own.
pose proof(YeM s p r Full)as Pair.
destruct(YyH s p r hp a Pair Fp H Own)as[Old|[Band|[->| ->]]].
2:{ apply High;lia. }
2,3:apply High;pose proof Fp as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
destruct(YJH s p r hp a Pair Fp H Own Old)as(b&len&Seg&Cell).
pose proof(proj1(Res p r(or_introl eq_refl)b len Seg))as Held.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yi guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVZ s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaL YI(Yi guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YqH s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfSc en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yiv s en bound child account storage eq_refl Access)Links(Yi0 s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End QbzM.
Module QbzN.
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
Import QG1 Q6P Qblf QbzE QbzF QbzM Q8Z Qar QhF Qb5 QY QU QBr QZ Qap QfQ QbDC QaF QbK QnW QoT QQ Qrq QaE QeN QN Qat QUG Qae Qcp.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhMs(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjF,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Ycr u bs tx msg fence first[(parent,previous)] ->YFQ u parent previous ->Ycu u parent previous ->Ycu v parent previous.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(YgxH s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
intros Res Log Full.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p).
{ injection View as Mem Dom Be;intros;rewrite Mem;now apply High. }
assert(Fa:Ycu a parent previous).
{ injection View as Mem Dom Be.
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhMr u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru(Ynw s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))parent previous Fr Full Res Keep). }
pose proof(YQ _ _ _ _ Roll Mu)as Ma.
pose proof(YLS a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Wc.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ord:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
refine(YhMf c v Yz4 parent previous o bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
- refine(YhMc u c parent previous _ Log).
intros j J;unfold Yj;rewrite Wc.
+apply Keep;rewrite Ord by lia;lia.
+intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Ord in Eq by lia;lia.
- refine(Yns a c parent previous Fa(proj1(evaluate_invariants _ _ _ _ Account))_ _).
+intros low(h&Ph&B);exists h;split;[unfold Yo;rewrite(Y7r a c None _(proj1 Ma)Account);exact Ph|exact B].
+pose proof Fa as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Own;apply Wc;intros i I Eq;subst q.
destruct(YfSY a parent previous hp _(YeM _ _ _ Fa)Fr H Own)as[E|[E|E]];try apply(f_equal w2n)in E;cbn in I;rewrite !Ord in E by lia;lia.
Qed.
End Return.
End QbzN.
Module QbzO.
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
Import QblR Q6P Qwc QbQv Qqz Qblf Qbz9 QbzJ QbzN QbzE QbzF Q96 QbP Qar QY QU Qv3 QcZ QZ QfQ QbV QaF QbK QnW QaD QRV QQ QJE QNY QxF Qrq QVl Qac QoF QeN QN Qdv Qd3 Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhMt(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaM x child rec((parent,previous)::rest) ->Yka x s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Ycu v parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(YgxG start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
assert(Lu:YFQ u parent previous).
{ pose proof(proj1(proj1(proj1 Bx)))as(_&All).
destruct(All child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhMc x u parent previous _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yj;rewrite Mem;apply(proj1 Prot).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Which as[->| ->].
- exact(YhMs bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow Cu Lu Pu).
- destruct(YgxI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhMf c v Yue parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
+refine(YhMc u c parent previous _ Lu).
exact(YhMR bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ).
+destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Max&_).
exact(YhMl u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Return.
End QbzO.
Module QbzP.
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
Import Q6P Qblf QbzK Q8Z Qar QhF Qb5 QY Qa2 QU QBr Qap QaF QbK QnW QoT QQ Qhy Qrq QaE QaR QN Qaq Qat QUG Qae Qcp.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhMu(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjF,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall owns,Y7 u bs tx msg fence first owns ->forall b len q,owns b len ->YB b len q ->memory v q=memory u q.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(YgxH s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
intros owns Rt b len q Held Cell.
pose proof Rt as(h&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b len Held)as(_&_&Limit).
assert(Below:w2n q+8<=w2n h)by(unfold YB in Cell;lia).
change(w2n h<=scratchStart)in Max.
assert(Keep:memory a q=memory u q).
{ injection View as Mem Dom Be.
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhMo u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru(Ynw s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))owns Rt b len q Held Cell). }
pose proof(YQ _ _ _ _ Roll Mu)as Ma.
assert(Hc:Yo c h).
{ unfold Yo;rewrite(Y7r a c None _(proj1 Ma)Account).
rewrite(YbI _ _(Ybx(strlit "heap_ptr")10)Yh0
ltac:(vm_compute;reflexivity)u a _(proj1 Mu)Roll);exact H. }
rewrite(YhMm c v Yz4 parent previous o bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q h Hc Below).
rewrite<-Keep;apply(YLS a c parent None(proj1 Ma)(proj1(proj1 Ia))Account).
intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia].
Qed.
End Return.
End QbzP.
Module QbzQ.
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
Import QblR Q6P Qbx9 Qwc QbQv Qqz Qblf QbzP QbzK Q96 Qbar QbP Qar QY QU Qv3 Qn9 QcZ QfQ QbV QaF QbK QnW QaD QRV QQ QJE QNY QxF Qrq QVl Qac QoF QeN Qm3 QaR QN Qaq Qdv Qd3 Qb9k Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhMv(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaM x child rec((parent,previous)::rest) ->Yka x s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall owns,Y7 s bs tx msg fence first owns ->forall b len q,owns b len ->YB b len q ->
(forall d k,YcJ s parent d k ->w2n b+len<=w2n d) ->memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(YgxG start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
intros owns Rt b len q Held Cell BeforeParent.
assert(Ru:Y7 u bs tx msg fence first owns).
{ refine(Yi0 s u _ _ _ _ _ _ Rt Dom Byte _(fun a _=>ltac:(now rewrite Mem))).
intros k I;apply Keys;right;exact I. }
rewrite<-Mem.
destruct Which as[->| ->].
- exact(YhMu bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow owns Ru b len q Held Cell).
- destruct(YgxI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Max&_).
destruct(Yf8Q u c hp Mu H Al Max Succ)as(top&Pt&_&Span).
assert(Below:w2n q+8<=w2n hp).
{ destruct Ru as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Bounds b len Held)as(_&_&Limit);unfold YB in Cell;lia. }
rewrite(YhMm c v Yue parent previous o bs pl rows n bo arr tx log buf msg fence first(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q top Pt ltac:(lia)).
refine(YgXr u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu hp old fresh warm L Succ q _).
right;split;[exact Below|];intros d k Alloc;left.
specialize(BeforeParent d k(YhJK u s parent d k(eq_sym Mem)Alloc)).
unfold YB in Cell;lia.
Qed.
End Return.
End QbzQ.
Module QbzR.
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
Import QblR QbwW Qwc QbQv Qqz Qbz9 QbzD Qbz1 QU6 Qcv QaD QQ QbQz Qac QN QfQ QbzO QbzB QbzQ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhMw(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YrH x en child rec parent prev kind message rest ->Yka x en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped en ->G en ->Y9q bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(exists rv,result=panSem.Return rv) /\YW6 en z parent/\Ycu z parent prev/\YhMU en z parent bs tx msg fence first.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
change((exists rv,result=panSem.Return rv) /\YW6 en(Yl z)parent/\Ycu(Yl z)parent prev/\YhMU en(Yl z)parent bs tx msg fence first).
rewrite<-End.
refine(YhMa en u last result parent prev kind bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhI8 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
destruct(accounting_slots bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm)as(N&Slots).
split;[exact N|split;[exact Slots|]].
split.
+exact(YhMt bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
+intros q(owns&b&len&R&Held&_&Cell&Gap0).
exact(YhMv bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm owns R b len q Held Cell Gap0).
Qed.
End Return.
End QbzR.
Module QbzS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QlS QcI Qbg1 QbWd QbWc Qb4L Qp6 Qxl Qwc Qb6 Qqz QbNb Qyq Qbak Qar QY Qag QU QBK Qjr Qxq Qr8 Qb4H Qt6 QaD QkZ QQ Qac Qb9 Qjq QaI QN Qaq Qas Qne Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yh.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R:= (fun s prior=>Yrx s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Lemma YhMx prior e w:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YJ ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl e=Yl x ->witer QkZ.journal_guard QkZ.journal_body e w ->Yl y=Yl w ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Fe W Fw Rm.
apply(YI2 w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YI2 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YetR e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Replay.
Import Parameters.
Theorem YhMy {F}(start x y e w:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Yl e=Yl x ->witer QkZ.journal_guard QkZ.journal_body e w ->Yl y=Yl w ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->Yka x y ->YIL x y log ->Yb8 x y bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\
exists ws item,YaC x ws item/\YaC y ws item/\Yks pl bs msg item.
Proof.
intros M Low Before After Ord Fe W Fw Byte Key(_&_&Dom&Mono)Pass Preserve(ws&item&L&Work&PW&Placed&Loc&C&Gap&prior& (rn&State) &Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YEW x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:Yrx x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YhMx x y bs pl rows n bo arr tx log address builder msg fence first prior e w M ltac:(lia)Ord Low Reg Before After Fe W Fw Rx)as Ry.
destruct(YgXd y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/YnZ ws item b len ->
(forall a,YB b len a ->memory y a=memory x a) /\
(forall top r,Yo y top ->Ybd y top r ->Yf8 prior(Yx r) ->forall c k,YZ r c k ->YV b len c k)).
{ intros b len O.
refine(YgXf x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya8 x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YV,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YV in*;tauto. }
assert(New:YaC y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yiz x y hp stop ws item Cache Grow Key Dom Byte _).
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YB,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YPq y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YV in*;tauto.
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YhMz(start x y:state 64 F)kb p:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
(p=YZq \/
(p=Ycs/\exists child,Ya x(strlit "kind")(n2w 2) /\
Ya x(strlit "child")child/\Yj x child 160<>panSem.Word(n2w 0))) ->evaluate(p,x)=(None,y) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\
exists ws item,YaC x ws item/\YaC y ws item/\Yks pl bs msg item.
Proof.
intros M Gx Lx Fit Before After Low Ord Which Run Layout.
assert(Path:exists e w,Yl e=Yl x/\
witer QkZ.journal_guard QkZ.journal_body e w/\Yl y=Yl w).
{ destruct Which as[->|(-> &child&K&Ch&Flag)].
- exact(Ygm2 x y M Run).
- exact(YgOm x y child M K Ch Flag Run). }
destruct Path as(e&w&E&W&T).
destruct(YgOk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y e w M Gx Lx Fit Before After Low Ord E W T)as((_&Pres) &Prot&_&_&Pass).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(YhMy start x y e w bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
M Low Before After Ord E W T Byte _ Prot Pass Pres Layout).
refine(Yar _ _(proj1 decoder_keeps_ws) (p,x)(proj1 M)_ _ _ Run).
destruct Which as[->|(-> &_)];vm_compute;reflexivity.
Qed.
End Restore.
End QbzS.
Module QbzT.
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
Import QaA Qbg1 QbzS Qb4L Qb8j QDN QT QBg Qr8 QbQG Qn9 Qap Qt6 QaD QkZ QQ Qac Qb9 Qjq QaR QN Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yh.
Lemma YhN0 {F}(p x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcJ p parent b len ->YFx x tx log b len.
Proof.
intros(prior&Rm&Fl&Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.
 
Lemma YhN1 {F}(p s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->Yaw(YcJ p parent)r) ->packet_live p s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya8 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Lemma YhN2 {F}(p x en e w:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YJ ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl e=Yl x ->witer QkZ.journal_guard QkZ.journal_body e w ->Yl en=Yl w ->YIL x en log ->
(forall b len,YcJ p parent b len ->exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live p en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\
(forall b len,YcJ p parent b len ->forall a,YB b len a ->memory en a=memory x a).
Proof.
intros M Tx Ord Low Regs Before After E W T Pass Own(prior&Rm&Fl&Clear).
assert(Keep:forall b len,YcJ p parent b len ->YetX en log b len(Yf8 prior) /\
forall a,YB b len a ->memory en a=memory x a).
{ intros b len Old.
destruct(Own b len Old)as(owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YFx x tx log b len).
{ apply(YhN0 p x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf3z x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(Yf8 prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Pass b len _ Lo Size FitAll G). }
split;[|intros b len A;exact(proj2(Keep b len A))].
exists prior;split;[|split;[exact Fl|]].
- exact(YhMx x en bs pl rows n bo arr tx log address builder msg fence first prior e w
M Tx Ord Low Regs Before After E W T Rm).
- intros hp r Hp Ready Reg b len c k Alloc Seg.
exact(Yf41 en log b len _ hp r(proj1(Keep b len Alloc))Hp Ready Reg c k Seg).
Qed.
Lemma YhN3 {F}(p x y:state 64 F)parent child bs pl rows n bo arr tx log address builder msg fence first lo:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH child ->YM5 x y child ->packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros Before After Fr R Live.
pose proof R as(G0&D&B&W).
destruct(YK9 p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)as(L&Rx&Apart).
pose proof Rx as(_& (_&_&_&_&_& (hp&os&fs&ws&H&Al&Cap&_) &_) &_).
refine(YhN1 p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ Apart).
refine(YwG x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Rx _ ltac:(intros;now rewrite G0)Before After).
constructor;[exact H|unfold Yo;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(Y8t _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
End QbzT.
Module QbzU.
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
Import QaA Qbg1 QbWd QbzT QbWc Qbg2 Qbg3 Q23 Qp6 Qwc Qar QY QT QU QN4 Q7U QBK QUS Qjr Qcv QbQG Qn9 Qap QaF Qpj QaD QQ QJ Qac QaS QaR QN Qaq.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>Y7 v bs tx msg fence first(YcJ origin parked).
Local Lemma journal_region:YS bs pl rows n bo arr tx log builder fence first log YJ.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.
Let LowFrame:=fun x y:state 64 F=>
(forall low,YaJ low(globals x) ->YaJ low(globals y)) /\
(forall b len,YcJ origin parked b len ->forall a,YB b len a ->w2n a+8<=scratchStart ->memory y a=memory x a).
Theorem YhN4(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl en=Yl s ->evaluate(Yi guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf3W,h)=(None,last) ->Yl t=Yl last ->Good s ->Own s ->LowFrame s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(Ygm1 s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygm3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygm4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YLq _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygm2 h u Mh Restore)as(e&w&E&W&T).
destruct(YgOk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(YlD _ YZq eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygm0 u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YM5 u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
assert(Rt:Y7 h bs tx msg fence first(YcJ origin parked)).
{ exact(proj1(YgmB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O). }
pose proof(proj2(YhN2 origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Mh ltac:(lia)Ord Low journal_region Before After E W T Pass(fun b len A=>ex_intro _ _(conj Rt A))
(YhN3 origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior)))as Words.
split.
- rewrite(proj1 Change),<-(proj1 Fee);exact(proj2(proj2(proj2 High))).
- intros b len A a Cell L;rewrite(Y8t _ _ _ Fr Change a L),(Words b len A a Cell).
exact(Y8t _ _ _ Fr Fee a L).
Qed.
Theorem YhN5(s en mid:state 64 F)child message empty:code s=Yh ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s Ycs en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(Ycs,en)=(None,mid) ->Good en ->Own en ->returned_deposit s en mid child message \/LowFrame en mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgOm en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgOk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_&High&_&_&Pass).
split;[exact(proj2(proj2(proj2 High)))|].
intros b len Alloc a Cell L.
exact(proj2(YhN2 origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass(fun c k T=>ex_intro _ _(conj O T))La)b len Alloc a Cell). }
destruct(YgmA _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhN4 en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End QbzU.
Module QbzV.
Import Qcz QdD.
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
Import HostMemory.
Import Qqn QIx QblR QbiO Qbg4 Qbrc Qp6 Qbro Qbry Qwc Qbfy QbQE Qee Q7h QHf Qqz Qbz9 QbzL QbzR Qbz1 Qbz8 Qbfx Q8Z QbiE QU6 Qdb QbP Qar QY QT Qcv Qan QZ QaF QbK QnW QoT QQ QJE QNY Qa6 Qai Qce QJ QaS QoF QN Qdv QG Qd3 QdX Qad QfQ QbzU QbzE QbzF QbzN Qbz7 Qbjg Qb6 Qbg3 QOd Qzt QwS QbQG Qyq QaD Qac QbzB QbzP QbRD Qn9 QaR Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhN6(s:S) (rest:list(word 64*word 64))bs tx msg fence first q:Prop:=exists p pr b len,List.In(p,pr)rest/\Y7 s bs tx msg fence first(YcJ s p) /\
YcJ s p b len/\YB b len q.
Definition YhN7(s z:S)parent rest bs tx msg fence first:Prop:=forall q,YhMT s parent bs tx msg fence first q ->YhN6 s rest bs tx msg fence first q ->memory z q=memory s q.
Theorem YhN8(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:mapped s ->Ylj s parent prev ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh8v head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Y0J s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->YFQ s parent prev ->
(exists rv,result=panSem.Return rv) /\YW6 s z parent/\Ycu z parent prev/\YhN7 s z parent rest bs tx msg fence first.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog)
(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail Fit Before After LogLow Addr Tail LogPlace.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Frame).
assert(Ae:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
pose proof(YgtH s bs tx msg fence first parent prev[]Chain Rlog)as Own0.
destruct(YhN5 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parent
s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parent Frame(Tail parent prev(or_introl eq_refl)))
(Ya4 s en bs tx msg fence first Frame _ Own0))as[Bad|(Grow&LowCells)];[contradiction|].
pose proof(YgmD s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YLh child a Fc(or_intror L)))).
assert(St:Ya5 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YgmF s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YzP s en mid bs tx msg(YyV s en bs tx msg Frame)Replay(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeQ bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Y8s s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y8s s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
change((exists rv,result=panSem.Return rv) /\YW6 s(Yl z)parent/\Ycu(Yl z)parent prev/\YhN7 s(Yl z)parent rest bs tx msg fence first);rewrite<-End.
refine(YhMp s u last result parent prev child ew bs tx msg fence first(YhN6 s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YiV mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YhMQ bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(E0&Slots).
split;[exact E0|split].
2:{ pose proof(Ygld s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
split.
2:{ intros q Old(park&pr0&b&len&InRest&Own&Alloc&Cell).
destruct(YhN5 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s park
s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en park Frame(Tail park pr0(or_intror InRest)))
(Ya4 s en bs tx msg fence first Frame _ Own))as[Bad|(_&Cells0)];[contradiction|].
rewrite(YhMu bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok _((proj1(proj2(proj2(proj2 Ix0))))_ Own)b len q Alloc Cell).
rewrite MemX,(Cells0 b len Alloc q Cell(YhMV s parent bs tx msg fence first q Old)).
now rewrite(f_equal memory Frame:memory en=memory s). }
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;rewrite(f_equal globals Frame:globals en=globals s)in Grow.
destruct(Grow low Bound)as(h&H&B);exists h;split;[|exact B].
rewrite(f_equal globals X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
assert(Dx:memaddrs x=memaddrs s)by exact(eq_trans(f_equal(@memaddrs _ _)X)
(eq_trans(proj1(evaluate_invariants _ _ _ _ Pre))(f_equal(@memaddrs _ _)Frame))).
assert(KeepLow:forall b len,Qkk.Yev s parent b len ->forall a,Qaq.YB b len a ->Qs5.Yed s parent a ->memory x a=memory s a).
{ intros b len Rel a C W;rewrite MemX,(LowCells b len(or_introl Rel)a C).
- now rewrite(f_equal memory Frame:memory en=memory s).
- destruct(YHd s parent prev b len a(YeM _ _ _ Pk)Rel C)as(h&_&Bound&Cap).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(YgrK s x bs tx msg fence first parent prev Fr Dx GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)KeepLow)as(Cx&Px&_).
refine(YhMs bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Cx _ Px).
refine(YhMc s x parent prev _ LogPlace);intros i I;unfold Yj;rewrite MemX;apply Slot;lia. }
refine(YbJL s mid y parent _ Slots).
intros i I;apply Slot;lia.
Qed.
Theorem YhN9 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YFQ s parent prev ->
(exists rv,result=panSem.Return rv) /\YW6 s z parent/\Ycu z parent prev/\YhN7 s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow LogPlace.
destruct(Yh9A input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YLh child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
change((exists rv,result=panSem.Return rv) /\YW6 s(Yl z)parent/\Ycu(Yl z)parent prev/\YhN7 s(Yl z)parent rest bs tx msg fence first);rewrite<-End.
refine(YhMp s u last result parent prev child ew bs tx msg fence first(YhN6 s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::YiF) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yvb;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygld s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrK s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Lx0:YFQ x parent prev).
{ refine(YhMc s x parent prev _ LogPlace);intros i I;unfold Yj;rewrite MemX;apply Slot;lia. }
destruct(YhMq head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok Lx0)as(E0&Slots&PacketY&KeepY).
split;[exact E0|split;[refine(YbJL s x y parent _ Slots)|split;[exact PacketY|]]].
2:{ intros q Old _.
refine(YhMW s x y parent bs tx msg fence first(proj1(proj2(proj2(proj2 Ix0))))_ _ KeepY q Old).
- refine(Y1X s x child parent prev _ Fr Ahead Pk).
intros a Bound;rewrite MemX;apply Hi;[destruct Fc as(Pf&_);lia|exact Bound].
- intros a(owns&b&len&Rt&O&H&C&_);rewrite MemX;exact(LowCells owns Rt b len O H a C). }
intros i I;unfold Yj;rewrite MemX;apply Slot;lia.
Qed.
Theorem YhNA input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->YcB bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YFQ s parent prev ->
(exists rv,result=panSem.Return rv) /\YW6 s z parent/\Ycu z parent prev/\YhN7 s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LogPlace.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yz)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcB bs tx msg fence first s child).
{ refine(Ygj8 bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhN9 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LogPlace).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhNB input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->
(kind=n2w 2 ->YcB bs tx msg fence first before child/\Yj before child 112=panSem.Word message) ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Y0J s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
(exists rv,result=panSem.Return rv) /\YW6 s z parent/\Ycu z parent prev/\YhN7 s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary Tail.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ enough(H:(exists rv,result=panSem.Return rv) /\YW6 s z parent/\Ycu z parent prev/\YhMU s z parent bs tx msg fence first).
{ destruct H as(Rv&Sl&Pk&W);split;[exact Rv|split;[exact Sl|split;[exact Pk|]]].
intros q Old _;exact(W q Old). }
refine(YhMw bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
assert(LogPlace:YFQ s parent prev).
{ pose proof(proj1(proj1(proj1 Boundary)))as(_&All).
pose proof Return as(Chain&_&_&_&_&_&_&Fr&_).
destruct(All child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhMc before s parent prev _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yj;apply(proj1 Protection).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhNA input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow LogPlace).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh8U start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhN8 before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail Fit Before After Low Addr Tail LogPlace).
exact(Yh8w head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End QbzV.
Module QbzW.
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
Import QmH QaA Qbv9 Qb4L Qp6 QbRF Qoc QbQI QbRD Qwc Q8Y Qbjg Qqz QU6 Qdb Qar QhU Qn9 QmY QbV QaF QaD QoT QQ QjN Qac QeN QN Qa8 QoS Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhNC(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl x=Yl pre ->clock x<=clock pre ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbS start pre ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->YeA bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->YrH pre en child rec parent prev kind message rest ->Y0J en((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YoD x ep en High(YmE ep en Same))as Hentry.
destruct(Ynu bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(Yt6 start pre x X Cut Buffer)as Bank.
destruct(YzU start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaM x child rec((parent,prev)::rest)).
{ unfold YaM;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yie pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros p pr I.
destruct(YhFb p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch Id)))))as((_&_&Logx) &_).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof(Yetd x ep en log Same Pass)as PassEnd.
assert(Single:Ycr x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(YgtH x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(YlG _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:Ypo x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yz)with scratchStart;lia. }
pose proof(Y1X x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yg7k x ep en p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
intros b len Alloc;pose proof(Back b len Alloc)as Old.
split;[exact Old|exists(YcJ x p);auto].
Qed.
End Entry.
End QbzW.
Module QbzX.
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
Import Qb4L Qb8j Qp6 QbRF Qoc QbQI Qwc Q8Y Qqz QU6 Qdb Qar QdY QhU Qn9 QfQ QbV QaF Qt6 QaD QoT QQ QjN Qac Qkk QN Qa8 Qae Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import alignment.
Local Opaque evaluate Yh.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhND(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl x=Yl pre ->clock x<=clock pre ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbS start pre ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->YeA bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->YrH pre en child rec parent prev kind message rest ->YyC en((parent,prev)::rest).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YoD x ep en High(YmE ep en Same))as Hentry.
destruct(Ynu bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(Yt6 start pre x X Cut Buffer)as Bank.
destruct(YzU start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaM x child rec((parent,prev)::rest)).
{ unfold YaM;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yie pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct Hentry as(H&_&D&Grow).
refine(YfAU x en root stack child rec _ h N Tl Ph D Grow _ _).
- intros a A;apply H;change(w2n Yz)with scratchStart;lia.
- intros p pr b len I Rel.
destruct(R p pr(or_intror I)b len Rel)as(O&_).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof Live as(prior&Rm&Fl&Clear).
assert(Old:YcJ x p b len)by(now left).
destruct(Bounds b len O)as(Lo&Size&Fit0).
pose proof(packet_journal x p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live Old)as Apart.
pose proof(Yf3z x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(Yf8 prior)Rm Rt O Apart(fun _ T=>T) (fun top q P Ready0 Q d m S0=>Clear top q P Ready0 Q b len d m Old S0))as Group.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit0. }
exact(proj2(Yetd x ep en log Same Pass b len _ Lo Size FitAll Group)).
Qed.
End Entry.
End QbzX.
Module QbzY.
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
Import QmH QaA Qbv9 Qb4L Qp6 QbRF Qoc QbQI QbRD Qwc Q8Y Qbjg Qqz QU6 Qdb Qar QhU Qn9 QmY QbV QaF QaD QoT QQ QjN Qac QeN QN Qa8 QoS Qad QZ QbzV Qbz4 QbvB QbzB QfQ Qkk QY Qap.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QiI QaR Qb6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNE {F}(s t:state 64 F)ev parent previous:Ypo s t ev ->YH parent ->w2n ev+280<=w2n previous ->Ycu s parent previous ->forall b len,Yev t parent b len ->Yev s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YBY s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YhNF(start x en z:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YeA bs tx msg fence first x ->YrH x en child rec parent prev kind message rest ->Yka x en ->Yb8 x en bs tx msg fence first ->YrF x ->YhN7 en z parent rest bs tx msg fence first ->forall p pr,List.In(p,pr)rest ->YhMG en z p.
Proof.
intros(Head&_)Ready Target Hentry Pass.
destruct(Ynu bs tx msg fence first x x eq_refl Ready)as(_&_&Fields&_).
pose proof(proj1 Target)as Ch.
destruct Target as(_&_&_&_&Floor&Gap&Above&Fp&_).
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros Order Kept p pr InRest b len Rel q Cell.
assert(I:List.In(p,pr)((parent,prev)::rest))by now right.
destruct(YhFb p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch Id)))))as((_&_&Logx) &_).
assert(Single:Ycr x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros other h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(YgtH x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(YlG _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:Ypo x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yz)with scratchStart;lia. }
pose proof(Y1X x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
pose proof(YdY en bs tx msg fence first _ _ Back(Pass _ Own))as Re.
assert(Alloc:YcJ en p b len)by now left.
apply Kept.
- exists(YcJ en p),b,len;split;[exact Re|split;[exact Alloc|split]].
+destruct Single as(o&Rt&R).
exact(proj2(R p pr(or_introl eq_refl)b len(YhNE x en child p pr Hi Fr AboveP(Tl p pr I)b len Rel))).
+split;[exact Cell|].
intros d k ParentAlloc.
exact(proj2(proj1(proj1(Order child rec _ Ch)))d k(Y1X x en child parent prev Hi Fp Above(Tl parent prev(or_introl eq_refl))d k ParentAlloc)p pr InRest b len(Back b len Alloc)).
- exists p,pr,b,len;exact(conj InRest(conj Re(conj Alloc Cell))).
Qed.
End QbzY.
Module QbzZ.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import QIx QblR QbbB QbjG Qbs2 Qbs3 Qp6 Qwc Q8Y Qqz Qbz0 Qbz5 QbzV QT Qan QcW FrameIterationWork Qba QaD Qa1 QQ Qa6 Qab Qai QJ Qaa QN QG QdX.
Import QbvB QbvA QbzW QaM Qee QY QbzX QbzY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhNG input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeA bs tx msg fence first pre ->w2n msg+176<=scratchStart ->YrF pre ->evaluate(YU,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbP(dec_clock pre)post j ->YhMB pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Ord Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh9F input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhMI start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Ord Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(Yh9E bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YaE _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YhNC start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
pose proof(YhND start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Packets.
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YgG pre mid en tx msg(Ygw pre mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
refine(conj Room(conj Entry _)).
assert(Loc:kind=n2w 2 ->YcB bs tx msg fence first pre child/\Yj pre child 112=panSem.Word message).
{ intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgYi pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct(YhNB input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary Tail)as(Rv&Sl&Pk&Keep).
refine(conj Rv(conj Sl(conj Pk(conj Packets _)))).
exact(YhNF start pre en z child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Sep Ready Return Protection Pass Ord Keep).
Qed.
End QbzZ.
Module Qbza.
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
Import Qqn QSf QbrY QbXN Qp6 Qwc Qqz Qbz2 Qbfx QU6 Qdb QY Qhr Qcv QZ QcW FrameIterationWork Qba QbV QaD Qa1 QQ Qzt QwS Qai Qcr Qce Qac QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNH(x y:S):Prop:=forall child rec p r tail,YaM x child rec((p,r)::tail) ->Ya5 y p r/\ Yuw y p r/\Yuh y p r tail/\
exists l,YCH y p r l/\Yj y p 88=panSem.Word l.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNI(x y:S)lower j:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock x ->mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->YuE start x ->YhNH x y ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->YuE start y.
Proof.
intros Mstart Base U0 P0 Time M Gx Lx Fit Small Before After Low Addr Bank Full Next Credit Run On Clean.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YuE start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
pose proof Parent as(Chain&_&_&_&Lo&ChildGap&Above&Fr&Gap&_).
destruct(Next child rec p r tail Chain)as(St&Ex&Pk&Slot).
assert(Placed:Ycl y)by(exists p,r;refine(conj Fr(conj _(conj Gap St)));lia).
destruct(Ygle en z y p r bs tx msg fence first Small(YQ _ _ _ _ Call Me)Placed Suffix Exit)as((_&Obs&_) &_).
refine(YhME start x y lower child rec p r tail Mstart Base U0 P0 Time _ Full Chain _ St Ex Pk Slot).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock y<=clock x-1)in Ct;lia.
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yz)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia. }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbza.
Module Qbzb.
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
Import Qnc QbrN QbXN Qp6 QfP Qwc Qqz Qbfx QU6 Qdb QY Qhr Qfa Qcv QmY QcW FrameIterationWork Qba QaD Qa1 QQ QbO Qcr QJ Qac QN Qf9.
Import QhU QblR Qbwn Qbwm QbrY QbvB Q8Y QXS Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbz0 Qbza QbV Qa8 QaF.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNJ(x y:S)hp j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->Yvp start x bs tx msg fence first ->YhMB x y ->YeA bs tx msg fence first x ->YrF x ->Yo x hp ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->YhIf x z p hp) ->YhNH x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YhNH x y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1&R1&Sp).
pose proof Current as(C2&R2&Sp2).
rewrite C1 in C2;injection C2 as<-;rewrite R1 in R2;injection R2 as<-.
pose proof(YlC _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as<- <- <-.
destruct(Next child rec p r tail(proj1 Parent))as(St&Ex&_&_&Slot).
refine(conj St(conj Ex(conj _ Slot))).
exact(YhMC start x en z y child rec p r tail bs tx msg fence first hp
Full Next(proj1 Parent)Protection Read Old Heap Small(YQ _ _ _ _ Call Me)Suffix
Exit(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbzb.
Module Qbzc.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import QIx QblR QbrY QbbB QbjG Qbs1 Qbs2 Qp6 Qwc Q8Y Qqz QT Qan FrameIterationWork QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdX.
Import Qbs3 QbxI QbxJ QbxK QbvB QbXN QcW Qba Qa1 Qad Qae Qbww Qb6 Qbz0 Qbza Qbzb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhNK input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeA bs tx msg fence first pre ->w2n msg+176<=scratchStart ->YrF pre ->YhMB pre post ->evaluate(YU,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbP(dec_clock pre)post j ->YhNH pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh9F input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp&o&f&w&Ptr&_&Cap&_).
refine(YhNJ start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YhJZ start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(Yh9E bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YgG pre mid en tx msg(Ygw pre mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
apply(YhJ0 en z parent h bs tx msg fence first).
refine(YhJY input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0&_&_&_&H0&_&Limit&_);unfold Yo in H,H0;rewrite H in H0;injection H0 as<-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgYi pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qbzc.
Module Qbzd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY Qb6 Qqz Qbfv QU6 QY Qgq Qh5 QZ Qap QfQ QaF Qbk Qzt QXS QeN Qkk QN Qa8 Qi1 QoS Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhNL {F}(s t:state 64 F)ev parent previous:Ypo s t ev ->YH parent ->w2n ev+280<=w2n previous ->Ycu s parent previous ->forall b len,Yev t parent b len ->Yev s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YBY s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YhNM(start x en y:S)child rec parent prev rest kind message bs tx msg fence first:Yvp start x bs tx msg fence first ->YuE start y ->YrH x en child rec parent prev kind message rest ->Yka x en ->Yb8 x en bs tx msg fence first ->YglY en y parent prev bs tx msg fence first ->Ycr y bs tx msg fence first[(parent,prev)] ->Yvp start y bs tx msg fence first.
Proof.
intros((B&Per) &All)Next Par(High&_)Pass((A&Cur&_) &Obs&Pres&_) (own&Rt&Single).
pose proof Par as(Cs&_&_&_&Lo&Gap&CAbove&Fr&Room&_).
destruct(Per child rec _ Cs)as((l&_& (_&Full&_) &_) &_).
destruct(All child rec _ Cs)as(X&Old&Reg).
split;[exact Next|].
intros p b others(Ep&Rp&Sp1).
destruct B as(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_).
pose proof Cs as(E&R&Chain).
unfold YF in Ec,E,A,Ep;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
assert(O:Yd1 x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yz)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(YpS _ _ _ _ _ NP)as(Links&_).
pose proof(YpA x y parent prev _ _ SpP Links O)as Sy.
pose proof(YlC _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists(fun a n=>own a n \/X a n);split.
- exact(Yij y bs tx msg fence first own X Rt(Pres X(Pass X Old))).
- intros q v[Same|I]base len Rel.
+destruct(Single q v(or_introl Same)base len Rel);auto.
+destruct(YlG _ _ _ _ _ NP q v I)as(Above&Fq).
assert(Hi:Ypo x y parent).
{ intros a H;apply O;split;[now right|intro Bad;subst a].
rewrite Yq in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Reg q v(or_intror(or_intror I))base len(YhNL x y parent q v Hi Fq Above(Full q v(or_intror I))base len Rel));auto.
Qed.
End Qbzd.
Module Qbze.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY Qb6 Qqz Qbfv QU6 QY Qgq Qh5 QZ Qap QfQ QaF Qbk Qzt QXS QeN Qkk QN Qa8 Qi1 QoS Qad QbV Qbvc Q8Y Qbb5 QaR Qn9 Qbww QHf Qbfx.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhNN(s:S)ev b len d size:Yev s ev b len ->Yev s ev d size ->b=d/\len=size.
Proof.
intros(t&k&n&o&c&P&K&N0&O&C&Small&_& -> &End)
(v&x&y&z&q&V&X&_&Z&Q&Bound&_& -> &Last).
rewrite P in V;injection V as<-.
rewrite K in X;injection X as<-.
rewrite O in Z;injection Z as<-.
rewrite C in Q;injection Q as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|lia].
Qed.
Lemma YhNO(s z t:S)child top ev rec tail bs tx msg fence first hp:YaM s child top((ev,rec)::tail) ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((child,top)::(ev,rec)::tail) ->Ycu t ev rec ->Yb8 s t bs tx msg fence first ->Yb8 z t bs tx msg fence first ->
(forall b len,YcJ t ev b len ->YcJ z ev b len) ->YhIx s z ev hp bs tx msg fence first ->Ycr t bs tx msg fence first[(ev,rec)].
Proof.
intros Chain(_&_&Saved&_) (X&Rt&Old) (tab&k&n&o&c&size&stride&Sl&Ready&_)Pass Last Back Origin.
destruct(classic(exists b len,Yev t ev b len))as[(b&len&Seg)|None].
2:{ exists X;split;[exact(Pass X Rt)|].
intros p r[E|[]]b len Rel;injection E as<- <-;exfalso;apply None;now exists b,len. }
assert(One:w2n msg+176<=w2n b/\exists owns,Y7 t bs tx msg fence first owns/\owns b len).
{ destruct(Origin b len(Back b len(or_introl Seg)))as[[Del|(l&cap&Slot&D&C&Sm&Low& ->)]|(_&New)].
- destruct(Old ev rec(or_intror(or_introl eq_refl))b len Del)as(O&H).
split;[exact H|exists X;exact(conj(Pass X Rt)O)].
- destruct(Saved top ev ltac:(exists child,top,((ev,rec)::tail);split;[exact Chain|now left]))as((_&_&Logs) &_).
destruct(Logs l b cap Slot D C Sm Low)as(H&Y&R&O).
split;[exact H|exists Y;exact(conj(Pass Y R)O)].
- destruct(Pass X Rt)as(h&_&_&_&Ptr&_).
destruct(New(proj1(YhGX t ev tab k n o c size stride Sl Ready h Ptr b len Seg)))as(H&Y&R&O).
split;[exact H|exists Y;exact(conj(Last Y R)O)]. }
destruct One as(H&Y&R&O);exists Y;split;[exact R|].
intros p r[E|[]]d width Rel;injection E as<- <-.
destruct(YhNN t ev b len d width Seg Rel)as[<- <-];auto.
Qed.
End Qbze.
Module Qbzf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY QbvB QbRD Q8Y Qgq Qh5 Qn9 QZ QfQ QbV QaF QbO Qbk QwS Qce QeN QN Qa8 Qi1 Qae QoS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import QbvD Qbfx Qbwk Qbwj Qqz Qdb QQ QY Qap Qad Qb0 Qcr QXS QjN Qes Qbwl QbS5 Qac Qfa Qhr.
Import Qbzd Qbze QU6 Qbww Qb6 Qbfv Qzt QbY6.
Lemma YhNP(start s en z t:S)child top ev rec tail bs tx msg fence first hp kind message:Yvp start s bs tx msg fence first ->YuE start t ->YrH s en child top ev rec kind message tail ->Yka s en ->YeA bs tx msg fence first s ->w2n msg+176<=scratchStart ->mapped z ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl t=Yl u) ->YIo en z ev rec bs tx msg fence first ->Yb8 s en bs tx msg fence first ->YhIx en z ev hp bs tx msg fence first ->Yvp start t bs tx msg fence first.
Proof.
intros Old Next Parent Prot Read Low M End Exit Pass Origin.
pose proof Next as((e&q&rest&rt&st&Post&Nt&Sp&_) &Xt).
pose proof(proj1 Post)as(E&R&_).
destruct(YaN _ _ _ Nt)as((Fr&Gap&_) &_).
assert(St:Ycl t).
{ exists e,q;exact(conj Fr(conj(YcE t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt&T) &_).
pose proof(proj1(Ygle en z t ev rec bs tx msg fence first Low M St End Exit))as Fields.
refine(YhNM start s en t child top ev rec tail kind message bs tx msg fence first Old Next Parent Prot Pass Fields _).
pose proof Fields as(New&Obs&Pres&_).
pose proof New as(A&B&_);unfold YF in A,E.
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(proj1 Parent)as Current.
destruct Old as((_&Per) &All).
refine(YhNO s z t child top ev rec tail bs tx msg fence first hp Current Read(All child top _ Current)
(proj1(proj1(proj2 T))) (YeO s en t _ _ _ _ _ Pass Pres)_ _ _).
- assert(Id:YIo z z ev rec bs tx msg fence first).
{ refine(conj(proj1 Exit)(conj(proj1(proj2 Exit))(conj _(conj _(conj _ _)))));[intros a W;reflexivity|intros owns Rt;exact Rt|intros;reflexivity|intros;reflexivity]. }
exact(proj1(proj2(proj2(proj1(Ygle z z t ev rec bs tx msg fence first Low M St End Id))))).
- intros b len Alloc.
refine(proj1(YhIa z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
+now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya5 u ev rec)by(change(Ya5(Yl u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhIc h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
- intros b len Alloc;destruct(Origin b len Alloc)as[Prev|Fresh];[left|now right].
destruct(Per child top _ Current)as((l&_& (_&Tail&_) &_) &_).
refine(Y8b s en ev rec Fr(Tail ev rec(or_introl eq_refl))_ b len Prev).
intros p _ W;exact(proj1 Prot p W).
Qed.
End Qbzf.
Module Qbzg.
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
Import Qnc QbrN QbXN Qp6 QfP Qwc Qqz Qbfx QU6 Qdb QY Qhr Qfa Qcv QmY QcW FrameIterationWork Qba QaD Qa1 QQ QbO Qcr QJ Qac QN Qf9.
Import QhU QblR Qbwn Qbwm QbrY QbvB Q8Y QXS Qae Qzt Qbww Qb6 Qbzf QSf Qbwk QfQ QaF Qce.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNQ(start y z:S):YuE start y ->
(Yl y=Yl z \/exists(h u:S),mapped h/\Yl h=Yl z/\evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->forall ev rec,YF z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &Bank&Slot) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Obs:YF z e/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,YhIb e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h&u&M&H&Run&Y)].
- unfold YF;rewrite<-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya5 u e r)by(change(Ya5(Yl u)e r);rewrite<-Y;exact St).
destruct(YhIc h u e r M Fr Gap Su Run)as(Ah&Ch&Words).
unfold YF;rewrite<-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae&Cr&Words);unfold YF in Ae,A;rewrite A in Ae;injection Ae as<-;rewrite C in Cr;injection Cr as<-.
exists y,l;auto.
Qed.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNR(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->Yvp start x bs tx msg fence first ->YuE start y ->YeA bs tx msg fence first x ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->Yb8 x en bs tx msg fence first/\exists hp,YhIx en z p hp bs tx msg fence first) ->Yvp start y bs tx msg fence first.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->Yvp start y bs tx msg fence first).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(View:return_view z p r).
{ refine(YhNQ start y z
Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h&u&H&Catch&U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yl h));rewrite H;exact(YQ _ _ _ _ Call Me). }
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)as(Pass&hp&Back).
exact(YhNP start x en z y child rec p r tail bs tx msg fence first hp kind m Full Next Parent Protection Read
Small(YQ _ _ _ _ Call Me)Suffix Exit Pass Back). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbzg.
Module Qbzh.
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
Import Qbz7 QbP Qar Qhr Qag Qe5 Qf5 QbQG QbD QaF QaD QQ Qcr Qac QoF QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Catch.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhNS(s t:state 64 F):mapped s ->Ycl t ->evaluate(YwS,s)=(None,t) ->Frozen s ->Frozen t.
Proof.
intros Ms Stack Run Storage.
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(YmF,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YtI en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_).
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s(set_locals(locals s)u)parked D Bt _(fun a L=>Words a ltac:(lia))Storage).
intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
Lemma YhNT(z t:state 64 F):mapped z ->Ycl t ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl t=Yl u) ->Frozen z ->Frozen t.
Proof.
intros M Pl[E|(h&u&H&Run&U)]Live.
- exact(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z t parked E Live).
- refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked U _).
refine(YhNS h u _ _ Run(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z h parked H Live)).
+change(mapped(Yl h));now rewrite H.
+change(Ycl(Yl u));now rewrite<-U.
Qed.
End Catch.
End Qbzh.
Module Qbzi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY Qb6 Qqz Qbfv QU6 QY Qgq Qh5 QZ Qap QfQ QaF Qbk Qzt QXS QeN Qkk QN Qa8 Qi1 QoS Qad QbO QbRD Qn9 QbQG Qar QbV.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhNU {F}(s t:state 64 F)ev parent previous:Ypo s t ev ->YH parent ->w2n ev+280<=w2n previous ->Ycu s parent previous ->forall b len,YcJ s parent b len ->YcJ t parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &c&P&Data&Cap&Small&Heap& ->)].
- left;apply(YBY t s parent tab b len);[rewrite High by lia;exact Tab|symmetry;apply(High parent 136);lia| |exact T].
intros i Ii;symmetry;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite L in P;injection P as<-.
right;exists l,c;rewrite(High parent 88 ltac:(lia)ltac:(lia)), (High l 0 ltac:(lia)ltac:(lia)), (High l 16 ltac:(lia)ltac:(lia)).
auto 8.
Qed.
Lemma YhNV(start en y:S)parent prev tail bs pl rows n bo arr tx log buf address msg fence first lo:YuE start y ->YaM y parent prev tail ->Yd1 en y parent prev ->
(forall p r,List.In(p,r)tail ->packet_live en y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->Y0J y tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((ev&rec&rest&root&stack& ((A&C&_) &_) &N&Sp&_) &All)Ch Obs Frozen.
destruct(All parent prev tail Ch)as((l&_& (_&Tl&_) &_) &_).
destruct Ch as(E&R&Chain).
unfold YF in E,A;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst rest.
assert(Hi:Ypo y en parent).
{ intros a H;symmetry;apply Obs;split;[now right|intro Bad;subst a].
destruct(YaN _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros p r I.
destruct(Frozen p r I)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
intros h q P Q Reg b len d k Alloc.
exact(Apart h q P Q Reg b len d k(YhNU y en parent p r Hi Fr Above(Tl p r I)b len Alloc)).
Qed.
End Qbzi.
Module Qbzj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY Qb6 Qqz Qbfv QU6 QY Qgq Qh5 QZ Qap QfQ QaF Qbk Qzt QXS QeN Qkk QN Qa8 Qi1 QoS Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbzh Qbzi Qbfx Qbwk QbO QQ Qcr Qb0 Qfa Qhr Qce Qac Qn9 QbQG Qar QbRD QbV QaD.
Lemma YhNW(start x en z y:S)child rec parent prev rest kind message bs pl rows n bo arr tx log buf address msg fence first lo:YuE start x ->YuE start y ->YrH x en child rec parent prev kind message rest ->Yka x en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n msg+176<=scratchStart ->mapped z ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YIo en z parent prev bs tx msg fence first ->
(forall q v,List.In(q,v)rest ->packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->forall p b others,YaM y p b others ->Y0J y others bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(B&Per)Next Par(High&_)Before After Low M End Exit Frozen.
pose proof Next as((e&q&older&rt&st&Post&Nt&_) &_).
destruct(YaN _ _ _ Nt)as((F&Space&_) &_).
assert(St:Ycl y).
{ exists e,q;exact(conj F(conj(YcE y e q Post)(conj Space(proj1 Post)))). }
pose proof(proj1(Ygle en z y parent prev bs tx msg fence first Low M St End Exit))as((A&Cur&_) &Obs&_).
clear e q older rt st Post Nt F Space.
pose proof Par as(Cs&_&_&_&Lo&Gap&CAbove&Fr&Room&_).
intros p b others(Ep&Rp&Sp1).
destruct B as(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_).
pose proof Cs as(E&R&Chain).
unfold YF in Ec,E,A,Ep;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
assert(O:Yd1 x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yz)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(YpS _ _ _ _ _ NP)as(Links&_).
pose proof(YpA x y parent prev _ _ SpP Links O)as Sy.
pose proof(YlC _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
refine(YhNV start en y parent prev _ bs pl rows n bo arr tx log buf address msg fence first lo Next(conj A(conj Cur Sy))Obs _).
intros f v I.
exact(YhNT bs pl rows n bo arr tx log buf address msg fence first lo Before After en f z y M St End(Frozen f v I)).
Qed.
End Qbzj.
Module Qbzk.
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
Import Qnc QbrN QbXN Qp6 QfP Qwc Qqz Qbfx QU6 Qdb QY Qhr Qfa Qcv QmY QcW FrameIterationWork Qba QaD Qa1 QQ QbO Qcr QJ Qac QN Qf9.
Import QhU QblR Qbwn Qbwm QbrY QbvB Q8Y QXS Qae Qzt Qbww Qb6 Qbzf QSf Qbwk QfQ QaF Qce.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbzj QbRD Qn9 QbQG Qar QbV Qa8 QoS.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Local Abbreviation Tails:=(fun y:S=>forall e c older,YaM y e c older ->Y0J y older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNX(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->Yvp start x bs tx msg fence first ->YuE start y ->YeA bs tx msg fence first x ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(forall q v,List.In(q,v)tail ->packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) \/Tails y) ->Tails y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->Tails y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as[Keep|Direct];[|exact Direct].
exact(YhNW start x en z y child rec p r tail kind m bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
(proj1 Full)Next Parent Protection Before After Small(YQ _ _ _ _ Call Me)Suffix Exit Keep). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbzk.
Module Qbzl.
Import asm.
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
Import QbbU Qbwz Qbz7 Q8Z QbiE QbVp Qar QY QyS Qa2 Q7a QBr Qv3 QbQG QZ Qap QaF QnW QaD Qbn QQ QxF Qrq Qce QN QEL QbbT QQ4.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhNY(origin s t:S)parked p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow Init.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhJ4 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj(Yzh p)u t ev rec 1 r(Ydgo p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbI k _(Ybx k 8)(Yzh p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked D B K Keep _).
exact(YhML bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s u parked hp top Step(fun k I=>Saved k(or_intror I))Init).
Qed.
Theorem YhNZ(origin s t:S)parked ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Init.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbI k _(Ybx k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx)) (eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K _ Init).
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
End Qbzl.
Module Qbzm.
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
Import Qbz7 QbVp Qar Qa2 QBr Qv3 QbQG QZ Qap QbU Qbt QaF QaD QQ Qhy QJ QN QQ3 QbX.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Suffix.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address(Qar.BuilderKeyBuffer buf)msg fence first lo).
Lemma YhNa(a c:state 64 F)parent:YH parent ->mapped a ->YF a parent ->evaluate(YnM,a)=(None,c) ->Frozen a ->Frozen c.
Proof.
intros Fr M A Account Live.
pose proof(Y7r a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After origin a c parked D B(fun k _=>Keys k)_ Live).
intros p Bound;apply(YLS a c parent None(proj1 M)A Account).
intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia].
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yso)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhNb(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yi6,s)=(r,t) ->Frozen s ->Frozen t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked Dom Be Keys _ Gi).
intros;apply HK;lia.
Qed.
Lemma YhNc(x s:state 64 F) (ev rec:word 64):mapped x ->w2n rec+104<=w2n ev ->Yw0 x scratchStart(w2n rec) ->evaluate(Yso,x)=(None,s) ->Frozen x ->Frozen s.
Proof.
intros Mx Gap Range Copy Gi.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Ydfz x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After origin x s parked Dx Bx _ _ Gi).
- intros k I;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;apply K;now left.
Qed.
End Suffix.
End Qbzm.
Module Qbzn.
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
Import QblR Qbx9 Qwc QbQv Qqz Qblf Qbzl Qbz6 Qbz7 Qbzm Q96 QbP Qar QhF Qb5 QY QU QBr Qv3 QbQG QcZ Qap QfQ QbV QaF QbK QnW QaD QoT QQ QJE QNY QxF Qrq QaE QVl Qac QoF QeN QN Qdv Qat Qd3 QUG Qcp.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhNd(origin s u a c:S)parked child parent previous:let builder:=BuilderKeyBuffer buf in
let Good:=fun v:S=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yh0,u)=(None,a) ->evaluate(YnM,a)=(None,c) ->Good u ->Good c.
Proof.
intros builder Good BL LT Joint Ch M Name Fr Low Gap Parent Iu Buf Zero View Roll Account Gu.
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
injection View as Mem Dom Be.
refine(YhNa bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
a c parent Fr(YQ _ _ _ _ Roll M) (proj1(proj1 Ia))Account _).
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhMM bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin
u a child bound x y parked M Name Fc Ru(Ynw s u child msg Mem Links)Roll Gu).
Qed.
Theorem YhNe(start head x s u v:S)parked child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaM x child rec((parent,previous)::rest) ->Yka x s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s s parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow Current Prior.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(YgxG start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
assert(Move:forall p,packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s u p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ intros q I;refine(YhMN bs pl rows n bo arr tx log buf address msg fence first lo Before After s s u q Dom Byte _ _ I).
- intros key InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite Mem. }
destruct Which as[->| ->].
- destruct(YgxH s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
refine(YhNY s c v parked Yz4 parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
exact(YhNd s s u a c parked child parent previous Before After Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero View Roll Account(Move parked Prior)).
- destruct(YgxI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhNY s c v parked Yue parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
refine(YhMK s u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu After _(Move parked Prior)Succ).
destruct(Move parent Current)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h r P R Reg b len d k Alloc;exact(Apart h r P R Reg b len d k(YhJK u s parent b len(eq_sym Mem)Alloc)).
Qed.
End Return.
End Qbzn.
Module Qbzo.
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
Import QblR QbwW Qwc QbQv Qqz Qbzn Qbz7 Qbzm QU6 Qar QyS Qag QU Qcc Qcv Qpz Qv3 QmG QbQG Qap QaF QaD QJv QQ QbQz QxF Qrq QJ QN Qy7 QQ3 QcJ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Frozen:=(fun origin v:S=>fun parked=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhNf(en s last origin:S)result parent prev kind parked:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcv.finish_body en Yd5 s ->YH parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(forall p v,(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->Yw0 v scratchStart(w2n prev)) ->
(forall p v o,(p=YjF \/p=Yld) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Frozen origin v parked) ->Frozen origin last parked.
Proof.
intros BL LT M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjF \/p=Yld) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjF;now split;[left|].
- exists Yld;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
refine(YhNb bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
t last parent _(YQ _ _ _ _ Prefix M)Fr Ev Release _).
exact(YhNc bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
u t parent prev(YQ _ _ _ _ Pick M)Gap(Range p u Which Arm)Run(Account p u None Which Arm(or_introl eq_refl))).
Qed.
Theorem YhNg(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop parked:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YrH x en child rec parent prev kind message rest ->Yka x en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped en ->G en ->Y9q bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Frozen en en parent ->Frozen en en parked ->Frozen en z parked.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow Current Prior.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After en last z parked(eq_sym End)_).
refine(YhNf en u last en result parent prev kind parked Before After Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhI8 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhNe bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v parked child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm Current Prior).
Qed.
End Return.
End Qbzo.
Module Qbzp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QlS QcI Qjp QhH Qxl Qb6 Qblo Qbff QbNb QY QT QmQ QaS QN Qaq Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yh.
Lemma YhNh {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf x ws bs ->Yks pl bs msg item ->Yre x y ws bs ->YEF x y bs tx msg fence first ->Yb8 x y bs tx msg fence first ->
(forall low,YaJ low(globals x) ->YaJ low(globals y)) ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->memaddrs y=memaddrs x ->be y=be x ->Ycf y ws bs/\YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Placed Loc Band Words Pass Mono Key Dom Byte.
split.
{ refine(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
intros;apply Band;lia. }
pose proof(YEW x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
pose proof(Pass owns Rt)as Target.
refine(YPq y ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C)))Target).
destruct Target as(stop&os&fs&wm&Ptr&Align&Bound&_).
destruct C as((hp&H&Al&Lim&Base&Cache) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yiz x y hp stop ws item Cache Grow Key Dom Byte _).
pose proof Cache as(_& (_&Slot) &_&Earlier&Ready).
destruct Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
intros b len a Region Within.
destruct Region as[(-> & ->)|S].
- unfold YB in Within;apply Band;lia.
- destruct(Loc b len S)as[(Low&Hi)|Late].
+pose proof(YtY x hp item Ready b len S).
unfold YB in Within;apply Band;lia.
+exact(Words owns Rt b len(or_intror(or_intror S))Late a Within).
Qed.
End Qbzp.
Module Qbzq.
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
Import QIx Qbg3 QbiV Qp6 Qwc Q5v Qb6 Qqz QbiY QbiZ QDN Qar QY QT QU Qcv Qr8 QZ Qap QaF QaD QQ QJ QaR QN Qae Qbo Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Rows:=fun(s:state 64 F)L=>Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem YhNi(s en mid:state 64 F)child message:mapped en ->YF en child ->YH child ->G en ->Live en ->returned_deposit s en mid child message ->exists x y rv hp len key,reached finish_body s(Yi guestFn_set_code)x/\
table_heap_frame en x hp(Yab hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\
Yo x(Yab hp(len+n2w 8)%w) /\
Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\
Yj x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yz/\
Yb8 en x bs tx msg fence first/\Yfx en x tx msg/\YqX en x bs tx msg/\
Ygm6 en x child/\Yj x child 160=panSem.Word(n2w 0) /\
evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L).
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(YgrX s en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZr en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(YgrS en x bs pl rows n bo arr tx log builder msg fence first _ _ Step(Yqh en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(YgrT en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Bridge:(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L)).
{ split.
- intros L Start.
refine(YwG en x hp _ bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Start Step _ Before After).
intros k I;rewrite Gl,(proj1 Fee);destruct I as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros L End.
destruct Back as(MemG&Dom&Byte).
pose proof End as(prior& (rn&_&_&_&_& (p&old&fresh&warm&Ptr&Align&Lim&_) &_) &_).
assert(Globals:globals mid=globals y)by exact(f_equal snd MemG).
refine(YwG y mid p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L End _ ltac:(intros;now rewrite Globals)Before After).
constructor;[exact Ptr|unfold Yo;now rewrite Globals|exact Align|exact(conj(N.le_refl _)Lim)|now rewrite Globals|now rewrite Globals|exact Dom|exact Byte|].
intros;now rewrite(f_equal fst MemG:memory mid=memory y). }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Bridge)))))))))))))))))).
Qed.
End Install.
End Qbzq.
Module Qbzr.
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
Import Qhe Qbg3 Qbzq Qp6 Qwc Qee Q7h QbiR Qbj9 QDN Qar QY QT QU Qcv Qan Qr8 Qap QaD Qcd QQ Qa6 Qai QJ Qac Qaa QN QG QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhNj(head s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:Prop:=let Rows:=fun(x:state 64 HostMemory.HostMemory)L=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
exists x y rv hp len key L,reached finish_body s(Yi guestFn_set_code)x/\
mapped x/\Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YBx x child rec bs tx msg/\YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\
Ycv bs tx msg fence first x key/\
Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\
Yb5 x Yc9 Yc8 YG/\
evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) /\Rows x L/\~Rows y L.
Theorem YhNk input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YBx en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->Yak bs tx ->YcB bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->returned_deposit s en mid child message ->Yl en=Yl s ->
(exists L,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\
~Ybw mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->YhNj head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble Order
Loc Msg Fr Rlo Gap Sp Low Ret Frame(L&Start&Lost).
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(YhNi head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Front&Back).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YLh _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yca en x bs tx msg fence first addr Res K)]. }
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(YgsS start x y rv Map Base(Yn _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YBx x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(YgmF en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Y8s en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
exists x,y,rv,hp,len,key,L;do 13(split;[assumption|]).
split;[apply Front;exact(YcN s en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Before After Frame Start)|].
intro End;exact(Lost(Back L End)).
Qed.
End Qbzr.
Module Qbzs.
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
Import Qbib Qp6 Qwc Qbia QDN Qar QY QT QFQ QFt QU Qr8 QaD QQ Qab QJ Qac Qah QbLo QN Qas Qae.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Lemma lookups:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Lemma YhNl(x y:state 64 F):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Rows x ->Rows y.
Proof.
intros Data D B Rx.
pose proof Rx as(prior& (rn&_&_&_&_& (p&old&fresh&warm&Ptr&Align&Lim&_) &_) &_).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
refine(YwG x y p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Rx _ ltac:(intros;now rewrite Gl)Before After).
constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)Lim)|now rewrite Gl|now rewrite Gl|exact D|exact B|].
intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.
Theorem YhNm(s t:state 64 F)key ret:mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Rows x ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->Rows x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->Step s t/\Rows t.
Proof.
intros M Gs Ls Rs Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\Rows y).
assert(Lift:forall x,mapped x ->Step s x ->Rows x ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|exact(YhNl x y E D B Wx)].
exact(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(Ygrf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y0o s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\Rows y ->P(Yl y)).
{ intros(Sy&Wy).
pose proof(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(YQ _ _ _ _ Eval Mx)St Wy). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(Yx8 s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Wx Eval).
- intros y E D B;split;[|exact(YhNl s y E D B Rs)];exact(Ygrf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qbzs.
Module Qbzt.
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
Import Qbj1 Qbj7 Qbiy Qbj4 Qbiz Qbzs Qbib QbkI Qp6 Qwc Qbia QbN0 QbNI Qar QY QT Qbj5 QdI Qxq Qr8 QaD QQ Qa6 QJ Qah Qaa QN QG Qaz QaQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear:= (Yi guestFn_destroy_storage).
Theorem YhNn L input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
let Write:=fun x y=>Step x y/\Yj y tx 32=Yj x tx 32/\Rows y in
mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->Rows s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Yak bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->Step s t/\Rows t.
Proof.
intros D start G Live Step Rows Write Ms M Site Gs Ls Rs PL Before After Output Array Floor Order Body.
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(Ygs8 input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)Wy)). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(Ygrf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
exact(YhNl bs pl rows n bo arr tx log buf msg fence first packet address Before After L x y E Dom B(proj2(proj2 W))). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
destruct(YgsB head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap K Run)as(S&Eq&_).
refine(Lift y(YQ _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
pose proof Lx as(_& (_&_&_&_&_&_& (hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&_) &_) &_).
pose proof(w2n_lt hp)as Dim.
destruct Order as(Lo&Hi).
destruct(Yjw x y(YE bs)v(proj1 Mx)K ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
exact(YDw x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Lo Gap After Gl Dom B Keep(proj2(proj2 W))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_&Rx).
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(S&Eq&_).
refine(Lift y(YQ _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
exact(proj2(Yfym head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L Mx After Order Gx Rx K Run)).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&Rx).
pose proof(Yn _ _ _ _ _ _ Site Hit)as At.
pose proof(eq_trans Eq Sl)as Slot.
destruct(YgsQ start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v
Ms Gx Lx PL Before After Output Array Floor Slot T K At Run)as(S&Keep&_).
refine(Lift y(YQ _ _ _ _ Run Mx)(Join x y W(conj S(conj Keep _)))).
pose proof Rx as(_& (_&_&_& (h0&outer&rws&_&_&Id& (_&Slot0&_) &_) &_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(proj2 Slot0)as S0;rewrite Slot in S0;injection S0 as Eq0;subst tab.
pose proof(proj2(proj1(proj2 Gx)))as Fields.
pose proof(Fields(Build_record_table 32 20 24 8)_ ltac:(cbn;auto 10)Slot)as High.
rewrite Id in T,High.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(builder:=BuilderKeyBuffer buf).
destruct(YgsO x key bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Mx Before After High T K(YetM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx))as(_&_&_&Ext).
exact(YguX QG.entry_call start x y key v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K Rx Ext).
- exact(Lift s M(conj(YgrZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl Rs))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End Qbzt.
Module Qbzu.
Import SourceSemantics SourceAllocation Parameters.
Import HostMemory.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjh QaA Qb3 Qhe QbVB QbiU Qbic Qp6 QHV Qwc Qb8V QbjP QXe Qar Qb5 QY QT QU Qan Qr8 Qap QbK Qm5 QaD QgB QQ Qa6 QbMw Qai Qce QJ QaV QWp Qaa QaxY QaR QN Qaq Qas QG QaQ Qae Qcp QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhNo {F} L(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->Live origin ->G s ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->YgrQ origin s bs tx msg fence first key ->
(forall a,Ycz key 32 a ->YB key 32 a) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_) (_& (_&Fields) &_)
(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pf)Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YDQ _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Gap.
assert(Rows:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(Yfy7 start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia))as Step.
assert(Query:forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->YIZ hp r key).
{ intros hp r H A Tr.
pose proof(Ygrh s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
pose proof(proj2(Yf2q s tab key hp r(Yf2r s tab key K0)H A(proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite<-A;exact(Query hp r H A Tr)))as((next& (c&Post) &Bound) &_).
exists next;split;[exists c;exact Post|exact Bound].
Qed.
Theorem YhNp L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->YJ9 s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Yad s child ->Ybg s child msg ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Rows Reads PL Before After Output Array Floor Sponge Nibble Order
Ready Addr Fr Rlo Gap St Buf Links Body.
pose proof(YaO _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct Ready as[Sep|Held].
- destruct Reads as(Cache&Idx&_).
pose proof(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:Yd6 s bs tx key).
{ destruct Sep as[LowKey|H];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))LowKey)|now left]. }
destruct(Yf5 s bs tx key Idx Mode)as(Kp&Kb).
exact(YgLt input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
D(Yn _ _ _ _ _ _ Sys Path)U P Body ltac:(lia)ltac:(lia)Before After key Kp Kb Addr Rows).
- destruct(Ylf s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(Ygsn input ctxt s0 k lower sys s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L key ret
D Map Sys Path U P Rows Before After ltac:(lia)Tk Bk Addr Body ltac:(lia)).
Qed.
End Qbzu.
Module Qbzv.
Import QZ Qan Qb87.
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
Import Qb3 QIx Qbik Qbil QbiU QbUv Qp6 Qwc QbTl Qqz Qbff QDN Qar QT QU Qjn Qsq Qr8 QaD Qcd QQ Qab QJ Qac QaR QN Qaq QHM Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YhNq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top L:let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W(prior& (rn&Facts) &Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,Yo s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(Yc3 s hp p H P)in High;exact(W a Low High). }
destruct(YgLU s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After(fun _ _=>eq_refl)(fun _ _=>eq_refl)D B(fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
- exists next;split;[exists count;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(YwG u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Lu _ _ Before After).
1:constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
intros k I;destruct I as[<-|[<-|[<-|[]]]];rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem YhNr L(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yi guestFn_set_code)s YiJ en/\
mapped en/\G en/\Live en/\Ybw en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycz hp 32 a ->YB hp 32 a) /\
YgrQ s en bs tx msg fence first hp/\Yfx s en tx msg/\YqX s en bs tx msg/\
Yka s en/\YEF s en bs tx msg fence first/\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M Gs Ls Rows Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygrs s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylx _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L0 U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgJm head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L0;apply Band;lia).
pose proof(Ygrr s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next
Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(YgrR s en bs pl rows n bo arr tx log builder msg fence first hp next(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(Yqh en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
pose proof(YhNq s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next L Before After H Align ltac:(lia)Gl D B Above Rows)as EnRows.
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj EnRows(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(Ygke s en bs tx msg fence first hp H Above)(conj Updates End)))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(YnA hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc3 s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qbzv.
Module Qbzw.
Import Qan Qb87.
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
Import Qb3 Qbzv Qp6 Qwc Qbia Qbin QDN Qar QY QT QU Qr8 QaD Qcd QQ Qab QJ QaV Qac Qaa QN Qaq Qas QHM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yi guestFn_set_code).
Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem YhNs(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yi guestFn_jset)x ->mapped x ->Progress s x hash ->(forall a,Ycz hash 32 a ->YB hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->
(forall b x y v hash,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->Rows t.
Proof.
intros M Gs Ls InitialRows Code Len Addr Scratch Low Run Time Publish Account.
destruct(YhNr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor L s t ptr len key st pad frontier ret M Gs Ls InitialRows Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&EntryRows&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(Ygre head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiJ en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaO _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Rows x).
assert(Next:forall x y,I x ->Step x y/\Rows y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(Ygrd head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)Y). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(YgrZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- exact(YcN x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Before After E(proj2 Px)). }
assert(Pfin:I fin).
{ refine(Ygru en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial EntryRows)).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(Ygrb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+refine(YwG x y p top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L(proj2 Px)Frame _ Before After).
intros name InK;apply Keys;destruct InK as[<-|[<-|[<-|[]]]];discriminate.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty(proj2 Px))).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty(proj2 Px))). }
destruct(Move fin t(YQ _ _ _ _ Run M)Back Pfin)as((Eff&_) &Last);auto.
Qed.
End Rule.
End Qbzw.
Module Qbzx.
Import Qcz QdD Qan Qb87.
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
Import Qhe Qbif Qp6 QbiQ Qwc Qbiq QbiR Qbia Qbzu Qbzw Qbfe Qar QT QU Qan Qr8 Qap Qm5 QaD Qcd QQ Qa6 Qab Qai QJ QaV Qaa QN QG QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem YhNt L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->Rows s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(Yi guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YBx x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yi guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
pose proof(YaO _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YBx x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(YgrN s x child rec bs tx msg Fr Safe Replay Child). }
refine(YhNs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)L s t ptr len key st pad frontier ret lower M Gs Ls Initial Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros x y v tab desc hash Hit Mx((Gx&Lx&_) &Hash)Q T K V Slot Run _ Rx.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
destruct(Ygrk start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(YhNo L start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Rx Hash Q Before After Slot T K V At Run)as Ry.
pose proof Ry as(next& (rn&State) &Bound).
assert(Ly:Live y)by(exists next;split;[exists rn,L;exact State|exact Bound]).
destruct(YgrM start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YLs x y Safe)(conj Regions(conj Records Replay))))).
- intros b x y v h Which Hit Mx Px Key Run Ty Rx.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty Rx)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcL bs key \/Ycb x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yca s x bs tx msg fence first key Pass K)]. }
split.
+exact(proj1(Ygrx input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run)).
+exact(YhNp L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Rx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qbzx.
Module Qbzy.
Import Qcz QdD Qan Qb87.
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
Import QaA Qbiw Qbzs Qhe Qp6 QbiQ Qwc Qbiu QbiR Qbia Qbzx Qbfe Qar QY QT QU Qan Qr8 Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QaxY QN QG QaQ QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhNu {F} L(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun u:state 64 F=>Ybw u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
mapped start ->G s ->Live s ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros G Live Ms Gs(prior& (rn&N&C&D&Tg&R&O&E&Cv) &Pf)Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0&_&fresh0&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YDQ _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot)as Gap.
destruct(Ygs4 start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))as((last& (c&PostLive) &Bound) &_).
exists last;split;[exists c;exact PostLive|exact Bound].
Qed.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem YhNv L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->Rows s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(Yi guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->Rows x ->YBx x child rec bs tx msg ->evaluate(Yi guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(YhNt L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ce Ke Run _ Entry.
assert(Keep:forall x,Step en x ->YBx x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(YgrN en x child rec bs tx msg Fr Safe Replay Ce). }
refine(YhNm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)L en fin key rv Me Ge Le Entry Ke Run _ _).
- intros x y v tab value Hit Mx Sx Rx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcL bs key \/Ycb x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yca en x bs tx msg fence first key ToJournal(Yca s en bs tx msg fence first key ToEntry K0)). }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
pose proof(Yn _ _ _ _ _ _ Sys Here)as At.
pose proof(YhNu L start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Rx Ready PL Before After Output Array Floor Slot T K V At Eval)as Ry.
destruct(Ygs6 start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V At Eval)as(Gy&Ly&Regions&Records).
destruct(YgrM start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V(Yn _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YLs x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Rx Eval;pose proof Sx as(Gx&Lx&_).
exact(Destroy x y v(Yn _ _ _ _ _ _ Site Hit)Mx Gx Lx Rx(Keep x Sx)Eval).
Qed.
End Qbzy.
Module Qbzz.
Import Qcz QdD.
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
Import Qbzt Qp6 Qwc Qbzy Qbzr QT Qcv Qan QaD QQ Qa6 Qai QJ Qaa QN QG QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhNw input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
~YhNj head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Sys Path U P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order(x&y&rv&hp&len&key&L&At&Mx&Gx&Cx&Fr&Rlo&Gap&Ready&Code&Len&Addr&Scratch&Body&Rows&Lost).
pose proof Rows as(prior& (rn&State) &Bound).
assert(Lx:Live x)by(exists prior;split;[exists rn,L;exact State|exact Bound]).
apply Lost.
refine(YhNv L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc9 Yc8 YG rv
D Map Sys(Yn _ _ _ _ _ _ Path At)U P Time Gx Lx Rows Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body _).
intros a b v Site M Ga La Ra _ Run.
exact(YhNn L input ctxt s0 k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map M(Yn _ _ _ _ _ _ Sys Site)Ga La Ra PL Before After Output Array Floor Order Run).
Qed.
End Qbzz.
Module Qc00.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import Qqn QcI QGo Qjp Qbly Qbzp QbjB Qbg3 QhH Qp6 Qxl Qwc Qbfy QbQE Qee Qqz QU6 QbiR Qbfe QbNb Qyq Qar QY QT Qag Qjr Qcv Qan QaF QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qne QdX QaS Qbzr Qr8 Qbzz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhNx input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->Yl en=Yl s ->G s ->Live s ->returned_deposit s en mid child message ->forall L,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->Ybw mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_)
(J&ev&r&p&pr&kind&m&Stack&_)
(_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Frame Gs Ls Ret L Source.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YQ3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YBx s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgrN s en child rec bs tx msg Fc(YLs s en(YmE s en Frame))
(YyV s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcB bs tx msg fence first en child)by exact(YfP bs tx msg fence first s en child Frame Loc).
apply NNPP;intro Lost.
apply(YhNw input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec
D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YhNk input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame(ex_intro _ L(conj Source Lost))).
Qed.
End Qc00.
Module Qc01.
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
Import QbwT Qbwp Qbwm Qbwj Qbwk Qbwo Qbwn QY QyS Qag QU QUT Qcc Qcv Qpz Qv3 Qap QbU Qbt QaF QJv QQ Qrq QJ Qac QN QcJ Qbww Qb6 Qbwx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Import QSf QbbU QbxA Qbwp Qbwm Qbwk Qbx8 Qbwo Qbx0 Qbwn Q8Z QbiE QbNo Q96 Qar QY QyS QU QBr QUT QmG QZ Qap QaF QnW QQ Qce QN Q8W QbbT Qae QeN QVl Q6P Qcr Qwc QfQ Qbww Qb6 Qbwv QbiM Qbaz Qbb0 QIx Qbzm Qbzl Qbz7 Qbz6 QbQG QaD.
Section Older.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(origin:S)(parked:word 64).
Local Abbreviation Good:=(fun t:S=>packet_live origin t parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhNy(en s last:S)result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcv.finish_body en Yd5 s ->YH parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=YjF) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzs)) ->reached Qcv.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good v) ->Good last.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhI6 Qcv.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as Live.
pose proof(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin v t parked Frame Live)as Lt.
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|exact Lt].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YhNb bs pl rows n bo arr tx log buf address msg fence first lo Before After origin parked
t last parent _(YQ _ _ _ _ Run M)Fr Ev Release Lt).
Qed.
Theorem YhNz(head u v:S)child parent previous o
cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ylj u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Yzs,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Good u ->Good v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok Current Prior.
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YpG Ydb YIH _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YAi;cbn in Hit|- *;tauto. }
pose proof(YQ _ _ _ _ Succ Mu)as Mc.
refine(YhNZ origin c v parked parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After Mc Fr Low Gap Bc Ic Tail Ok _).
exact(YhMK origin u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu Logs Fu After Current Prior Succ).
Qed.
End Older.
End Qc01.
Module Qc02.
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
Import QcI Qjp Q23 QhH QfM QbRc Qbfy Q7h QU6 QbNb Qyq Qar QY Qr8 QbQG Qn9 QZ Qap QfQ QaF QeN QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YhO0 {F}(s mid:state 64 F)parent prev:YH parent ->Ycu s parent prev ->
(forall a,w2n prev+104<=w2n a ->memory mid a=memory s a) ->forall b len,YcJ mid parent b len ->YcJ s parent b len.
Proof.
intros(Floor&Roof&_)
(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Keep b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n prev+104<=w2n p ->w2n p+i<=w2n parent+280 ->Yj mid p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Keep.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
- left;refine(YBY s mid parent tab b len Tab _ _ T).
+apply(High parent 136);lia.
+intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite High in P by lia;rewrite L in P;injection P as<-.
rewrite High in Data,Cap by lia;right;exists l,z;auto 8.
Qed.
Lemma YhO1 {F}(start s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb parent:let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>Ybw y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
Layout s ->Packet s ->
(exists ws item,YaC s ws item/\Ycf mid ws bs/\Yks pl bs msg item/\
YbG mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
(forall b len,YcJ mid parent b len ->YcJ s parent b len) ->
(forall L,Rows s L ->Rows mid L) ->Layout mid/\Packet mid.
Proof.
intros builder Rows Layout Packet(ws&item&L&Work&PW&Placed&Loc&C&Gap&Old)Live(w&q&Cache&P&_&New)Back Step.
destruct(live_cache_unique s ws item w q(proj1 C)Cache)as(-> & ->).
split.
- exists ws,item,L;exact(conj Work(conj PW(conj P(conj Loc(conj New(conj Gap(Step L Old))))))).
- destruct(YK9 s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)as(R&RR&Away).
refine(Y3O mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R(Step R RR)_).
intros r I b len c k A;exact(Away r I b len c k(Back b len A)).
Qed.
Lemma YhO2 {F}(start before s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb
child rec parent prev message rest:let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>Ybw y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
(forall a,w2n rec<=w2n a ->Yglv child a ->memory mid a=memory s a) ->Layout s ->Packet s ->
(exists ws item,YaC s ws item/\Ycf mid ws bs/\Yks pl bs msg item/\
YbG mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
~(Layout mid/\Packet mid) ->exists L,Rows s L/\~Rows mid L.
Proof.
intros builder Rows Layout Packet Parked Return High LayoutS Live Cache Lost.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
apply NNPP;intro None;apply Lost.
refine(YhO1 start s mid bs pl rows n bo arr tx log buf address msg fence first lo kb parent
LayoutS Live Cache(YhO0 s mid parent prev Fr Pk _)_).
- intros a H;apply High;[lia|apply YLh;[exact Fc|right;lia]].
- intros L At;apply NNPP;intro Bad;exact(None(ex_intro _ L(conj At Bad))).
Qed.
End Qc02.
Module Qc03.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import Qqn Qbrt QbiO Qbg4 Qp6 Qbru QbjD Qbry Qwc Qbfy QbQE Qee Q7h QHf Qbfx Q8Z QbiE QU6 QbP Qar QY QT Qcv Qan QZ QaF QnW QaD QQ QJE QNY Qa6 Qai QJ Qac QaS QoF QaR QN Qdv QG Qa8 Qf9 QdX Qbwm Qbwn Qbwy Qbx9 Qbwj QbY6 Qae Qap QUT Qpz Qad QbxB Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc00 Qbz6 Qc01 Qbz7 Qc02 QbQG Qn9.
Theorem YhO3 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->G s ->Live s ->let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow Gs Ls Frozen Current Prior.
destruct(Yh9A input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay& (sn&_&Frame&_&_&_&_&Ret) &LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YhNx input ctxt s0 k lower sys head before s sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Frame Gs Ls Ret)as Rows.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YLh child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YhNy bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::YiF) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yvb;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygld s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrK s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Move:forall p,Frozen p s ->Frozen p x).
{ intros q LiveQ.
destruct(YK9 s s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LiveQ)as(L&Rq&Sep).
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x q Dom Byte _ _(YhMJ s mid q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(Rows L Rq)Sep)).
- intros key InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX. }
refine(YhNz bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked
head x y child parent prev o cell dir floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok _(Move parked Prior)).
destruct(Move parent Current)as(prior&St0&Fl0&Apart).
exists prior;split;[exact St0|split;[exact Fl0|]].
intros h0 q P0 Rq Reg b len d j Alloc.
refine(Apart h0 q P0 Rq Reg b len d j(YhO0 s x parent prev Fr Pk _ b len Alloc)).
intros a W;rewrite MemX;apply Hi;lia.
Qed.
End Qc03.
Module Qc04.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import Qbrc Qbrp Qbrs Qbro Qbs0 QIx Qbg4 Qp6 Qbrz Qwc Qbfy Qee Qqz Qbfx Q8Z QU6 Qdb QY QT Qcv Qan QZ QaF QaD QQ Qa6 Qai QJ QN QG Qf9 QdX Qad QbxC QbxE QbxH QblR QbQv Qbwm Qbwn Qae Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc03 QbQG Qar.
Theorem YhO4 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->YcB bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->G s ->Live s ->let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow Gs Ls Frozen Current Prior.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yz)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcB bs tx msg fence first s child).
{ refine(Ygj8 bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhO3 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow Gs Ls Current Prior).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qc04.
Module Qc05.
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
Import QmH QaA Qbv9 Qb4L Qp6 QbRF Qoc QbQI QbRD Qwc Q8Y Qbjg Qqz QU6 Qdb Qar QhU Qn9 QmY QbV QaF QaD QoT QQ QjN Qac QeN QN Qa8 QoS Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QiI QaR Qb6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhO5(start x en:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YeA bs tx msg fence first x ->YrH x en child rec parent prev kind message rest ->Yka x en ->Yb8 x en bs tx msg fence first ->forall p pr,List.In(p,pr)((parent,prev)::rest) ->Y7 en bs tx msg fence first(YcJ en p).
Proof.
intros(Head&_)Ready Target Hentry Pass.
destruct(Ynu bs tx msg fence first x x eq_refl Ready)as(_&_&Fields&_).
pose proof(proj1 Target)as Ch.
destruct Target as(_&_&_&_&Floor&Gap&Above&Fp&_).
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros p pr I.
destruct(YhFb p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch Id)))))as((_&_&Logx) &_).
assert(Single:Ycr x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(YgtH x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(YlG _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:Ypo x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yz)with scratchStart;lia. }
pose proof(Y1X x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
exact(YdY en bs tx msg fence first _ _ Back(Pass _ Own)).
Qed.
End Qc05.
Module Qc06.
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
Import QbiH Qbg4 Qbrf Qbrh Qbro Qbfy QbQE Q7h Qqz Qbfx Q8Z QbiE QU6 Qar QY QZ QaF QbK QnW QoT QQ QJE QNY Qce Qac QaR QN Qa8 Qf9 Qd3 Qbwm Qbwn Qbwy Qbx9 Qbwj QbY6 Qae Qap QUT Qpz Qad QbxD Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbzn Qc01 Qbzl Qbz7 Qblf QbQG Qyq QaD QU Qjr Qrq Qbg3 QJ Qcv.
Theorem YhO6(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked:mapped s ->Ylj s parent prev ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh8v head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->let Good:=fun v:S=>packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in(forall en mid,reached Qcv.finish_body s Ycs en ->Yl en=Yl s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(Ycs,en)=(None,mid) ->Ya en(strlit "msg")message -> ~returned_deposit s en mid child message ->Good mid) ->Good z.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_)
(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
pose proof(YgmD s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YLh child a Fc(or_intror L)))).
assert(St:Ya5 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YgmF s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YzP s en mid bs tx msg(YyV s en bs tx msg Frame)Replay(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeQ bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Y8s s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y8s s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
intros Before After Good Prefix.
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YhNy bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YiV mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YgxH mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
refine(YhNY s c y parked Yz4 parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Ok _).
refine(YhNd bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s mid x a c parked child parent prev Before After Jm(proj1 St)Mx Name Fr Low Gap Pm Ix Bx Zero View Roll Account _).
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x parked(f_equal(@memaddrs _ _)X) (f_equal(@be _ _)X)_ _(Prefix en mid Path Frame K Ch Pre Ms NoDep)).
- intros key InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX.
Qed.
End Qc06.
Module Qc07.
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
Import Qbg1 QbWc QbzS Qbg2 Qbg3 Q23 Qp6 Qwc Qyq QbVp Qar QY QT QU QN4 Q7U QBK QUS Qjr Qcv Qap QaF Qpj QaD QQ QJ Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Import QbzT QbWd QaA QbQG Qn9 QaR Q5v.
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>Y7 v bs tx msg fence first(YcJ origin parked).
Local Lemma journal_region:YS bs pl rows n bo arr tx log builder fence first log YJ.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.
Theorem YhO7(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl en=Yl s ->evaluate(Yi guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf3W,h)=(None,last) ->Yl t=Yl last ->Good s ->Own s ->Good t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(Ygm1 s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygm3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygm4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YLq _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygm2 h u Mh Restore)as(e&w&E&W&T).
destruct(YgOk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(YlD _ YZq eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygm0 u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YM5 u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
refine(YhN3 origin u t parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Change _).
refine(proj1(YhN2 origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Mh ltac:(lia)Ord Low journal_region Before After E W T Pass _(YhN3 origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior))).
intros b len A;exists(YcJ origin parked);split;[|exact A].
exact(proj1(YgmB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O).
Qed.
Theorem YhO8(s en mid:state 64 F)child message empty:code s=Yh ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s Ycs en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(Ycs,en)=(None,mid) ->Good en ->Own en ->returned_deposit s en mid child message \/Good mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgOm en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgOk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_&_&_&_&Pass).
refine(proj1(YhN2 origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass _ La)).
intros b len I;exists(YcJ origin parked);auto. }
destruct(YgmA _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhO7 en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qc07.
Module Qc08.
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
Import QbiH Qbg4 Qbrf Qbrh Qbro Qbfy QbQE Q7h Qqz Qbfx Q8Z QbiE QU6 Qar QY QZ QaF QbK QnW QoT QQ QJE QNY Qce Qac QaR QN Qa8 Qf9 Qd3 Qbwm Qbwn Qbwy Qbx9 Qbwj QbY6 Qae Qap QUT Qpz Qad QbxD Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbzn Qc01 Qbzl Qbz7 Qblf QbQG Qyq QaD QU Qjr Qrq Qbg3 QJ Qcv Qc05 Qc06 Qc07 Qp6 Qwc Qbrc QblR Q8Y QbRD.
Lemma YhO9(start before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r0:YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YeA bs tx msg fence first before ->Yka before s ->Yb8 before s bs tx msg fence first ->mapped s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Ylj s parent prev ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->evaluate(Qcv.finish_body,s)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
~YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y0J s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->List.In(parked,r0)rest ->packet_live s z parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros(Sep&Bank&_)Ready Protection Pass M Gs Ls Fit Low Addr Room Parked Return Run Flow Fail Before After Tail I.
pose proof Return as(Chain&_&_&Fr&Lo&_&_&_&_&A&_).
destruct(Yh8U start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhO6 before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked M Room Parked Return Flow _ Fail Before After _).
- exact(Yh8w head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
- intros en mid Path Frame K Ch Pre Ms No.
pose proof(YhO5 start before s child rec parent prev(n2w 2)message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Sep Ready Return Protection Pass parked r0(or_intror I))as Own.
destruct Parked as(_&e&r&p&pr&tag&m& (_&_& (ew&Empty) &_) &_).
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Frame).
assert(Ae:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
destruct(YhO8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parked
s en mid child message ew(proj1 M)Me(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)Fit Before After Low Addr Fr Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parked Frame(Tail parked r0(or_intror I)))
(Ya4 s en bs tx msg fence first Frame _ Own))as[Bad|Ok];[contradiction|exact Ok].
Qed.
End Qc08.
Module Qc09.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import QIx QblR QbrY QbbB QbjG Qbs1 Qbs2 Qp6 Qwc Q8Y Qqz QT Qan FrameIterationWork QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdX.
Import Qbs3 QbxI QbxJ QbxK QbvB QbXN QcW Qba Qa1 Qad Qae Qbww Qb6 Qzt QXS Qbzg.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbzk QbzW Qbzo Qa8 QbV QbRD Qn9 QaM QcZ QaF QZ Qc04 Qc08 Qbg4.
Theorem finish_tail input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeA bs tx msg fence first pre ->w2n msg+176<=scratchStart ->YuE start post ->evaluate(YU,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbP(dec_clock pre)post j ->forall e c older,YaM post e c older ->Y0J post older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh9F input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhNX start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
left.
destruct(Yh9E bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YaE _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YhNC start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
intros parked r I.
destruct(classic(kind=n2w 2))as[Is|Other].
{ subst kind.
destruct(classic(YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result))as[Normal|Fail].
2:{ exact(YhO9 start pre en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r Boundary Ready Protection Pass M Gen Le Fit Low Addr Room Entry Return Run Flow Fail
Before After Tail I). }
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YgG pre mid en tx msg(Ygw pre mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
refine(YhO4 input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass(proj1 Ready child(proj1(proj1 Return)))_ Entry Return Normal Room Pl Bo Flow Gen Le(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Return as(Chain&Link&_).
apply NNPP;intro Bad;apply(YgYi pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
refine(YhNg bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head pre en z child rec parent prev kind message rest result cell dir floor packet stop parked
Boundary Return Protection Before After M Gen _ Other Pl Bo Run Flow(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Entry as(J&e&r1&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))].
Qed.
End Qc09.
Module Qc0A.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import QIx QblR QbrY QbbB QbjG Qbs1 Qbs2 Qp6 Qwc Q8Y Qqz QT Qan FrameIterationWork QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdX.
Import Qbs3 QbxI QbxJ QbxK QbvB QbXN QcW Qba Qa1 Qad Qae Qbww Qb6 Qzt QXS Qbzg.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhOA input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeA bs tx msg fence first pre ->w2n msg+176<=scratchStart ->YuE start post ->evaluate(YU,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbP(dec_clock pre)post j ->Yvp start post bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh9F input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhNR start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
destruct(Yh9E bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YgG pre mid en tx msg(Ygw pre mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
split;[exact Pass|].
pose proof(proj1(proj1(proj1(proj1 Entry))))as(h&_&_&_&H&_&Limit&_).
exists h.
refine(YhJY input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H Limit).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgYi pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qc0A.
Module Qc0B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkF Qdb Qgq Qh5 QcZ QbV QaF QbK Qbk Qby QN Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
 
Definition YhOB(s:S)parent(mark:word 64):Prop:=scratchStart<=w2n(Yaa(memory s)parent 24) /\
w2n(Yaa(memory s)parent 32)<=w2n(Yaa(memory s)parent 40) /\
w2n(Yaa(memory s)parent 24)+w2n(Yaa(memory s)parent 40)<=w2n mark.
Lemma YhOC(start s y:S)parent prev tail ev rec:YbS start s ->YTj start y ->YaM s parent prev tail ->Yd1 s y parent prev ->YF y ev ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->Yad y ev ->
(forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->
(ev=parent/\rec=prev/\w2n old<=w2n top) \/
(exists kind msg,kind<>n2w 0/\YiM y rec parent prev kind msg/\
let mark:=Yaa(memory y)rec 56 in
w2n old<=w2n mark<=w2n top/\YhOB y parent mark)) ->YbS start y.
Proof.
intros(c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_&_&_&old&Old&Buff)
(p&b&others&root1&stack1&S1&N1&Sp1&L1&PB1)
(E&R&Chain)Obs A Cur Pl Route.
unfold YF in Ec,A;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(proj1 S1)as(Ep&Rp&_);unfold YF in Ep;rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(YpS _ _ _ _ _ N)as(Links&_).
pose proof(YpA s y parent prev _ _ Chain Links Obs)as Sy.
exists ev,rec,others,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1(conj Pl _)))))).
destruct Pl as(top&Top&_);exists top;split;[exact Top|].
destruct(Route old top Old Top)as[(-> & -> &Mono)|(kind&msg&NZ&Link& (Lo&Hi) &Base&Len&Room)].
- pose proof(YlC _ _ _ _ Sp1 _ Sy)as Same;rewrite Same.
exact(Yg18 s y root stack parent prev tail old top N Obs Mono Buff).
- pose proof(spill_child y ev rec parent prev kind msg _ NZ Link Sy)as Pushed.
pose proof(YlC _ _ _ _ Sp1 _ Pushed)as Same;rewrite Same.
pose proof(Yg18 s y root stack parent prev tail old(Yaa(memory y)rec 56)N Obs Lo Buff)as Prior.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;repeat split;assumption.
Qed.
End Qc0B.
Module Qc0C.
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
Import Qbcs Qcf QjF QY Q6h Qom QU QqV Qjn Qap Qth Qbcr QaO QaN QJ Qac Qah Qa4 QN Qks Ql4.
Open Scope N_scope.
Definition YhOD:=match Ygdc with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma YhOE:Ygdc=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]YhOD.
Proof. reflexivity. Qed.
Theorem YhOF {F}(s t:state 64 F)ev empty keys:prefix_target child_msg_mark keys(snd YxK)=Some child_msg_site ->
(forall key,List.In key keys ->framed key YEX=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybo s child_msg_site v/\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YA3 keys s v/\globals v=globals s/\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(Ygdd s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Zero&Foot).
destruct(YgK _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfJ _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yh)by(rewrite(Ylt _ _ _ _ At);exact C).
pose proof(Yf7 _(@Yd58 F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yj;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp fp Sp Fp.
rewrite capture_child_scratch in Path.
destruct(YUS _ _ _ _ _ _ _ _ Path eq_refl)as(arg&_&Next).
destruct(Yb53 child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []Ygdc eq_refl Next)as(pc&ls&rt&val&mid& (vs&A&L&_) &B&Rest).
injection A as<-.
set(st:=set_var(strlit "call_data")arg u)in*.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hsp:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))by(unfold st;cbn[set_var set_locals globals];now rewrite G).
pose proof(YaMd _ _ _ _ _ _ _ _ _ Fn Hsp L B)as Go.
rewrite YhOE in Rest.
destruct(Yb53 child_msg_mark _ _ _(strlit "child_mem_mark")One(strlit "frame_mem_mark") []YhOD eq_refl Rest)as(pc2&ls2&rt2&val2&mid2& (vs2&A2&L2&_) &B2&Rest2).
injection A2 as<-.
set(st2:=set_var(strlit "child_mark")val(set_locals(locals st)mid))in*.
assert(Fn2:FLOOKUP(code st2)(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(unfold st2;cbn[set_var set_locals code];rewrite(proj1(proj2 Go));unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st2)(strlit "frame_mem_ptr")=Some(ValWord fp))by(unfold st2;cbn[set_var set_locals globals];rewrite(proj1 Go);unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(YaMd _ _ _ _ _ _ _ _ _ Fn2 Hs L2 B2)as(_&_& ->).
assert(Test:spine_keeps(strlit "child_mem_mark")child_msg_mark YhOD=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(YelY _ _ _ _ _ _ Rest2 Test);apply YfS5.
Qed.
End Qc0C.
Module Qc0D.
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
Import Qc0C QPy QuB QkU Qqi QY Qk5 QPc QU QZ Qth QNj QaN QcH Qaw Qrl Qbl Qpa Qj4 QJ Qac Qa4 QN Qks Qbf QeD QnT Qa5.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition YhOG:=strlit "out_start"::strlit "caller"::strlit "to"::YdEy.
Theorem YhOH {F}(s t:state 64 F)ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybo s Qth.child_msg_site v/\
evaluate(Qth.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YA3 YhOG s v/\globals v=globals s/\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YhOF;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem YhOI {F}(s t:state 64 F)ev rec tail empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Yjo ev rec tail ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybo s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yj site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mem_mark")fp/\
YA3[strlit "out_start";strlit "out_size"]s site/\
Yj site ev 32=Yj s ev 32/\
Yl t=Yl last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymd s ->YiC site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YhOH s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Zero&Mark&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qth.child_msg_site,Ybo in Bind,Here;rewrite Yaow in Bind,Here.
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yh)by(rewrite(Ylt _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YJt(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd5D(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YQy(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa5.Yds in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YWj(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbD _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yj endc ev 216=panSem.Word(n2w 0));unfold Yj;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply(Mark sp);now rewrite<-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold YhOG,YdEy;cbn;auto 10. }
split.
{ change(Yj endc ev 32=Yj s ev 32);unfold Yj;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgNU v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YhOG;cbn;auto);assumption. }
intro Q;change(YiC endc m);eapply YdF7;[exact Cv|exact(YdF6 s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qc0D.
Module Qc0E.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdr QkY QyC Qgw QT QU QwH Qap Qak QaZ QaN MessageFields Qrl QxW Qaf QAn QJ Qac Qah QN QaY Ql8 Qay QcJ.
Open Scope N_scope.
Lemma YhOJ {F} root(start s t:state 64 F)m ret:code s=Yh ->Ya s(strlit "cm")m ->reached root start launch_tail s ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists entry pushed value,reached root start(Yi guestFn_start_child)entry/\
evaluate(Yi guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
Yl t=Yl pushed/\Yl entry=Yl s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\
YiZ entry YfI/\YA3[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(Yqx _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(Ydv _ _ _ _ _(Ymq(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6H s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdFA,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[<-|[]]]]];symmetry;assumption.
Qed.
Local Opaque evaluate.
Theorem YhOK {F} root(start s t:state 64 F)msg ret:reached root start(Yi guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->YiZ s YfI ->evaluate(Yi guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start YfK u/\evaluate(YfK,u)=(Some(panSem.Return ret),last) /\
Yy u=Yy s/\Yy t=Yy last/\
Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\YiZ u(strlit "csnap"::YfI) /\YA3[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Ygi,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Ygi Yi guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(Ydv Ygi _ u last ret(fun a b x Bad=>Yiq Ygi eq_refl a b _ Bad)Body)as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcQu g q _ _ _ eq_refl Guard)as Pass end.
destruct(YMm _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key[<-|[<-|[<-|[<-|[]]]]];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfI List.map List.In]in In;intuition discriminate|exact Val].
Qed.
Theorem YhOL {F} root(start s t:state 64 F)m ret:code start=Yh ->Ya s(strlit "cm")m ->reached root start Qrl.launch_tail s ->evaluate(Qrl.launch_tail,s)=(Some(panSem.Return ret),t) ->exists en opened frame ready endcall rv,reached root start(Yi guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yy en=Yy s/\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start YmI ready/\Yl ready=Yl opened/\YiZ ready(strlit "csnap"::YfI) /\
evaluate(YmI,ready)=(Some(panSem.Return rv),endcall) /\Yy t=Yy endcall/\YA3[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YP _ _ C0 _ _ Site)as C;destruct(YhOJ root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&Slots).
destruct(YhOK root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars&Kept).
assert(Cc:code caller=Yh)by(exact(YP _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y3G)YmI,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y3G)YmI)caller)in At.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y3G p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y3G extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yadf in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yy caller=Yy s);exact(eq_trans Data(f_equal(@Yy _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yy _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.
Local Opaque evaluate Yh.
 
End Qc0E.
Module Qc0F.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdr QkY QyC Qgw QT QU QwH Qap Qak QaZ QaN MessageFields Qrl QxW Qaf QAn QJ Qac Qah QN QaY Ql8 Qay QcJ.
Open Scope N_scope.
Import Qx5 QET QDm QN8 QG Qgq Qh5 QY.
Lemma YhOM {F}(start site ready entry final t:state 64 F)child rec:code start=Yh ->reached QG.entry_call start Qrl.launch_tail site ->clock t<=clock site ->YA3[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]site ready ->
(forall m,Ya ready(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) ->
(forall m,Ya ready(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) ->w2n rec+104<=w2n child ->Yd1 entry final child rec ->memory t=memory final ->YbLu start t rec.
Proof.
intros M R Time Slots Saved SavedFp Gap Watch End.
assert(Site:reached QG.entry_call start(discard "start_child" launch_args)site)by(eapply reached_child;[exact R|apply seq_left_run]).
destruct(Yb6P start _ _ M Site)as(mode&Checked&Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(Yb6Q _ _ Checked)as(-> &_).
destruct Seen as(old&sp&fp&_&_&_&_&W&V).
exists sp,fp;split.
- unfold Yj;rewrite End,Watch by(exact(Y4Y child rec rec 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply Saved;unfold Ya;rewrite Slots by(now left);exact W.
- split.
+unfold Yj;rewrite End,Watch by(exact(Y4Y child rec rec 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply SavedFp;unfold Ya;rewrite Slots by(now right;left);exact V.
+exists(discard "start_child" launch_args),site,launch_args.
exact(conj Site(conj(conj eq_refl eq_refl)(conj Time(conj W V)))).
Qed.
End Qc0F.
Module Qc0G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QSf Qbve QY QT QU QcZ QZ QbD Qap QfQ QaF QV7 QbG QQ QbDT Qs5 Q5J QJ QaS Qmv Qkl QN QG Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhON(s:S)child rec:=Ycu s child rec/\YhGZ s child rec/\
(forall a,Yed s child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n child)).
Theorem YhOO input ctxt s0 k(op opened entry:S)parent kind msg child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_frame_open)op ->mapped op ->Y8 op ->Ybh op ->YF op parent ->Yqo op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->mapped entry ->globals entry=globals opened ->(forall a,~YI1 rec a ->memory entry a=memory opened a) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YhON entry child rec.
Proof.
intros D start Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap.
pose proof(YG7 op opened _ Mo Arena Open Logic.I)as After.
pose proof(YQ _ _ _ _ Open Mo)as Mz.
pose proof(Ytt _ _ _ _(strlit "evm_empty")Empty Open)as Em.
rewrite G in R.
destruct(YfAR input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)as(c&r& [= <-] &Cr&_&Full).
rewrite R in Cr;injection Cr as<-.
destruct(YfTC input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)as(c&r& [= <-] &Cr&Where).
rewrite R in Cr;injection Cr as<-.
destruct(YfAn op opened parent kind msg(ValWord child)Mo Empty Act Cur Kind Msg Open)as(c&r&l& [= <-] &Cr&Slot&Pl).
rewrite R in Cr;injection Cr as<-.
destruct Fr as(_&Top&_).
specialize(Full ltac:(lia)).
change scratchEnd with 2965299200 in Top.
assert(Above:forall a,w2n rec+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,i<=232 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Same:forall a,Yed opened child a ->memory entry a=memory opened a).
{ intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[apply Fields;lia|apply Fields;lia|now apply Above]. }
split.
- apply(Yns opened entry child rec Full(Yz6 opened entry Mz Men));[intros low L;unfold YaJ;rewrite G;exact L|exact Same].
- split.
+exists l;split;[|rewrite Fields by lia;exact Slot].
intros b cap B C;rewrite Fields in B,C by lia;exact(Pl b cap B C).
+intros a A;exact(Where a(Y53 opened entry child rec a Full Same A)).
Qed.
End Qc0G.
Module Qc0H.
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
Import Qc0G QbVu QbVw QbfT QbfS QbVy QbVv QY QT Qag QU Qcc QcZ QZ QbD Qap QbDV QjW QaF QbG QQ Qs5 Qab Qai Qj8 QdG Qj4 QJ Qac Qmv QN QG Qxv Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YhOP input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp child cr out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_open)op ->mapped op ->Y8 op ->YF op parent ->Yqo op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yi guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->(forall a,~YI1 cr a ->memory entry a=memory opened a) ->reached QG.entry_call start(Yi guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->w2n cr+104<=w2n child ->scratchStart<=w2n cr ->Yj entry child 112=panSem.Word msg ->(YiC entry msg \/Yyw entry child cr msg) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YhON entry child cr ->~YHF final.
Proof.
intros D start Mtop Reach Mo Arena Act Cur K M Fp Sp Open Gentry Keep Re Ev' Cur' Fr Gap Bottom Ptr Mode U P Time Body(Pkc&_&Wc).
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
assert(Emp:Ybh entry)by exact(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Re(or_introl eq_refl)).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;lia).
assert(ScrE:forall a,Yed entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,Yed entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct Mode as[Quiet|Mode].
{ destruct Arena as(hp&f&sp0& (_&Fe&Se) &_&_&Low&Fit&Top&_).
rewrite Fp in Fe;injection Fe as<-;rewrite Sp in Se;injection Se as<-.
destruct(YfTO op opened parent kind msg fp sp(ValWord child)Mo Act Cur K M Fp Sp Low Fit Top Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite<-Gentry,Cur' in Cur3;injection Cur3 as<-.
refine(YgNP input ctxt s0 k entry final child cr out(cr+n2w 103)%w msg
D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Quiet Body _ _).
- apply(YtJ opened entry child _ Fr Fo).
intros cell Later;apply Keep;intros(off&Offs& ->).
rewrite !Yq in Later by lia;lia.
- rewrite Yq by lia;lia. }
assert(MoveC:forall en,reached(Yi guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->forall a,Yed entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YwM en a).
{ intros en R Eq a Own.
apply(Y0f input ctxt s0 k lower entry en cr child msg D U P Re
ltac:(rewrite Body;exact Time)Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:YgNK final child).
{ refine(YgNR input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body Frc _).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfTP input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body)as(_&Ocf&_).
assert(ActF:YF final child).
{ unfold YF;rewrite<-Ev';exact(Yar _ _(proj1 active_writer_table)(Yi guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YgNL final child ActF Starter(fun a A=>ScrE a(Ocf a A))).
Qed.
End Qc0H.
Module Qc0I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY Qag Qcc Qap Qak QR7 QbBM QaU Qbn QnA QgI QMi Q8X QdG QW1 Qj4 Qaf QJ Qbu Qah QdN Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhOQ ev a:=YeTF ev a \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Theorem YhOR input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Ykq mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhOQ ev a ->evaluate(Ykq,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yd0 Ykq mid P Ykq).
{ refine(Yyp _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf7 _ YbSd p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSd _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yhh,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yhh ls rt)by(exists vs;auto).
split.
*pose proof(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ymw(strlit "run_precompile")=true))as B.
rewrite(Yar _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*transitivity(memory s a);[|exact(proj2 H)].
destruct Outside as[Out|[->| ->]].
-- exact(YfHy input ctxt initial k p s args ls rt ev a rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Out(Y1O a Floor)Body Good).
-- exact(YfIM input ctxt initial k p s args ls rt ev 88 rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_introl eq_refl)Body Good).
-- exact(YfIM input ctxt initial k p s args ls rt ev 136 rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_intror eq_refl)Body Good). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
Theorem YhOS input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhOQ ev a ->Yj en ev 112=panSem.Word msg ->YiC en msg ->evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YdA2 en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YW1 en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykq mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YhOR input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qc0I.
Module Qc0J.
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
Import QG1 Qc0I QY QT Qag Qa2 Qe5 Qd2 Qf5 Qcc QZ QbD Qap QfQ QaF QV7 QbG QaU QQ Qs5 Qab QRP QbAz QdG Q5J Q5S Qj4 Qaf QJ Qac Qah QaS Qaa QN QG QbAF QlO QxC Qgx Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YhOT input ctxt s0 k p z rr ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->Ycu p ev rec ->
(forall a,Yed p ev a ->scratchStart<=w2n a) ->
(forall a,Yed p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yj p ev 112=panSem.Word msg ->YiC p msg ->evaluate(prologue,p)=(rr,z) ->Yaf rr ->YfIY p ev rec z.
Proof.
intros D start M Root Act Fr Pk Scr Out Ptr Quiet Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(q_step p p z ev rec(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl))))Mp(YQ _ _ _ _ Run Mp)).
- intros low Init.
refine(YfGB p z(fun u=>YaJ low(globals u))0 rr(proj1 Mp)Run Flow(N.le_0_l _)_ Init _).
+intros u t E;rewrite(f_equal snd E:globals t=globals u);auto.
+intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ L.
exact(YYn u t f args body ls rt r low(YP _ _(proj1 Mp)_ _ At)(Y3D f Wr)Enter L Ex Fl).
- intros a A.
refine(YhOS input ctxt s0 k p ev msg a rr z D Root Act Fr _ _ Ptr Quiet Run Flow).
+destruct A as[O|[->| ->]];[exact(Scr a O)|rewrite Off by lia;lia|rewrite Off by lia;lia].
+destruct A as[O|[->| ->]].
*destruct(Out a O)as[H|[H|H]];[right;now left|right;now right|left;now left].
*left;right;exists 8;split;[right;left;reflexivity|reflexivity].
*left;right;exists 232;split;[right;right;right;reflexivity|reflexivity].
Qed.
Theorem YhOU input ctxt s0 k s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycu s ev rec ->
(forall a,Yed s ev a ->scratchStart<=w2n a) ->
(forall a,Yed s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yj s ev 112=panSem.Word msg ->YiC s msg ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ycu t ev rec/\(forall a,Yed t ev a ->Yed s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YTE _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yy en=Yy s)by(unfold Yy;rewrite Mem,Glo;reflexivity).
destruct(YfIZ s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,YeF ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YJV _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,YeF ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
pose proof(YQ _ _ _ _ Run Ms)as Mt.
destruct(YhOT input ctxt s0 k en z rr ev rec msg D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))ltac:(change(Yj(Yl en)ev 112=panSem.Word msg);rewrite Entry;exact Ptr)ltac:(change(YiC(Yl en)msg);rewrite Entry;exact Quiet)B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yo z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->YeF ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,Yed z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(YfAp z ev rec hp a(YeM z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(Yns z t ev rec Pz(Yz6 z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y53 z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qc0J.
Module Qc0K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qc0G Qc0J QbfT QbfS QY QT Qax QZ QbD Qap QbDV QfQ QaF QkV QQ Qdu Qs5 Qai Qj4 QJ QN Qmz QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example child_start_cap_k:excludes_site YDc neutral(Yi guestFn_frame_start)=true/\
check_live false(Yi guestFn_frame_start)=true/\Yqq(Yi guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhOV input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yj s ev 112=panSem.Word msg ->(YiC s msg \/Yyw s ev rec msg) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YhON s ev rec ->YhON t ev rec.
Proof.
intros D start M Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run(Pk& (l&Pl&Slot) &Where).
assert(Range:forall a,Yed s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->w2n rec<=w2n a).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
intros a A;destruct A as[O|[->| ->]].
- destruct(Where a O)as[->|[->|(Lo&_)]];[| |lia];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Scr:forall a,Yed s ev a ->scratchStart<=w2n a)by(intros a A;exact(N.le_trans _ _ _ Rlow(Range a(or_introl A)))).
assert(Out:forall a,Yed s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a).
{ intros a A;destruct(Where a A)as[L|[L|(_&L)]];auto. }
assert(Result:Ycu t ev rec/\(forall a,Yed t ev a ->Yed s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w).
{ destruct Mode as[Quiet|Paid].
- exact(YhOU input ctxt s0 k s t ev rec ret msg D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run).
- refine(YfTP input ctxt s0 k s t ev rec ret D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out _ Run).
intros en R SF a A.
exact(Y0f input ctxt s0 k lower s en rec ev msg D U Pairs Rs ltac:(rewrite Run;exact Time)E Fr Ptr Rlow Paid R SF a(Range a A)). }
destruct Result as(Full&Sub&K8&K232&K88).
split;[exact Full|split;[|intros a A;exact(Where a(Sub a A))]].
exists l;split.
- intros base cap B C;apply Pl;unfold Yj in*;[rewrite<-K8;exact B|rewrite<-K232;exact C].
- unfold Yj in*;rewrite K88;exact Slot.
Qed.
End Qc0K.
Module Qc0L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbrB Qbe9 Qbsu QbfT QbfS QY QT Qag Qci Qe5 Qd2 Qf5 Qcc QjA QZ QbD Qap QaF QqP QbG QaU QQ QbS QnA Qab Qai QgI Qpv QdG Qaf QJ Qac Qaa QN QG Qa8 Qf9 QkT QbAF QlO QxC Qgx Qj4 QbER Qbd9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbsv QlO QNz QmL QlN Qc7 Qmz Qkp Qax QkV QNw Qbn Qah Qb4 Qdu QdG QbAy Qk1 QOq QbG Qqn Qce QdZ.
Local Example child_start_cap_k:excludes_site YDc neutral(Yi guestFn_frame_start)=true/\
check_live false(Yi guestFn_frame_start)=true/\Yqq(Yi guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhOW input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yj s ev 112=panSem.Word msg ->(YiC s msg \/Yyw s ev rec msg) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ygu s ev ->Yuw s ev rec ->Ya5 t ev rec/\Yuw t ev rec.
Proof.
intros D start MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run Placed Bank.
pose proof(path_mapped _ _ _ _ MappedStart Rs)as M.
assert(Both:YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
YfBS s t ev).
{ destruct Mode as[Quiet|Paid].
- destruct(YgeP input ctxt s0 k s t ev rec msg ret D Rs E Cur Fr Rlow Gap Ptr Quiet Run)as(Act&Cont&_).
split;[exact Act|split;[exact Cont|]].
intros a O.
exact(proj2(Y0D s t ev rec a ret M Empty E Cur Fr Gap(proj1(Yevg ev rec a Fr Gap O))
(YfZC input ctxt s0 k D s ev rec msg Rs E Cur Fr Rlow Gap Ptr Quiet a(or_introl O))Run)).
- destruct(YhBD input ctxt s0 k lower s t ev rec ret msg D MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Paid U Pairs Time Run)as(Act&Cont&_&Keep).
split;[exact Act|split;[exact Cont|]].
intros a O.
destruct(Yevg ev rec a Fr Gap O)as(Away&Low).
refine(Keep a ltac:(lia) (or_intror Low)_ Away).
destruct O as(i&I& ->);left;right;exists i;split;[cbn[List.In]in I;intuition congruence|reflexivity]. }
destruct Both as(Et&Ct&Fields).
pose proof Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&_).
destruct Bank as(b&n&old&B&Cap&Old&Bound&Side);rewrite Top in Old;injection Old as<-.
destruct child_start_cap_k as(Ex&Live&CapSafe).
assert(Init:Yd8(w2n rec)(globals s))by(exists fp,top;auto).
destruct(YY7 _ s t _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)YXR=Some(ValWord f))in Fptr;rewrite(Yb6C(Yi guestFn_frame_start)s t _(proj1 M)eq_refl Run)in Fptr;unfold YXR in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
assert(Next:Ya5 t ev rec).
{ split;[exact Et|split;[exact Ct|]].
split;[exact(Ytt _ s t _ _ Empty Run)|].
apply(YfBP s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:Yuw t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }
exact(conj Next NewBank).
Qed.
End Qc0L.
Module Qc0M.
Import Qc0H QbVu QbVz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbrB Qbe9 Qbsu QbfT QbfS QY QT Qag Qci Qe5 Qd2 Qf5 Qcc QjA QZ QbD Qap QaF QqP QbG QaU QQ QbS QnA Qab Qai QgI Qpv QdG Qaf QJ Qac Qaa QN QG Qa8 Qf9 QkT QbAF QlO QxC Qgx Qj4 QbER Qbd9 Qc0G Qc0K Qbve QfQ Q5J QV7 QaS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbsv QlO QNz QmL QlN Qc7 Qmz Qkp Qax QkV QNw Qbn Qah Qb4 Qdu QdG QbAy Qk1 QOq QbG Qqn Qce QdZ.
Import HostMemory.
Import ListNotations.
Import Qc0L Qo1 Qkl Qmv QcZ QU Qa2 Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOX(s:S)child rec:=Ya5 s child rec/\Yuw s child rec/\
(forall t:S,mapped t ->Yy t=Yy s ->YhON t child rec/\~YHF t).
Lemma YhOY(s:S)child rec:mapped s ->YhOX s child rec ->Ycu s child rec/\YhGZ s child rec.
Proof.
intros M(_&_&Next).
destruct(Next s M eq_refl)as((Pk&Place&_) &_);exact(conj Pk Place).
Qed.
Lemma YhOZ(s t:S)child rec:Yy t=Yy s ->YhOX s child rec ->YhOX t child rec.
Proof.
intros G(St&B&More).
split;[exact(Yh7 s t child rec G St)|split;[exact(Ydh9 s t child rec G B)|]].
intros y Y E;exact(More y Y(eq_trans E G)).
Qed.
Theorem YhOa input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp len child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_open)op ->mapped op ->Y8 op ->Ybh op ->YF op parent ->Yqo op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj op msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yi guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->(forall a,~YI1 rec a ->memory entry a=memory opened a) ->reached QG.entry_call start(Yi guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->Yj entry child 112=panSem.Word msg ->(YiC entry msg \/Yyw entry child rec msg) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return ret),final) ->YhOX final child rec.
Proof.
intros D start M Reach Mo Arena Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open G Keep
Hit E R Fr Ptr Mode U P Time Run.
pose proof(YG7 op opened _ Mo Arena Open Logic.I)as After.
destruct(YT0 op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room
Len Good Open After)as(c&r& [= <-] &_&C&Low&Gap&Placed&_).
rewrite<-G,R in C;injection C as<-.
destruct(YdhA op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room
Len Good Open)as(c&r& [= <-] &C&Bank).
rewrite<-G,R in C;injection C as<-.
assert(Fields:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j&Small&Eq).
pose proof(proj2(Yevg child rec _ Fr Gap(ex_intro _ i(conj I eq_refl))))as H.
rewrite Eq,Yq in H by(pose proof(w2n_lt child);lia);lia. }
pose proof(path_mapped _ _ _ _ M Hit)as Men.
pose proof(YhOO input ctxt s0 k op opened entry parent kind msg child rec
D Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap)as Seed.
pose proof(YhOV input ctxt s0 k lower entry final child rec ret msg D M Hit(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))E R Fr Gap Low Ptr Mode U P Time Run Seed)as(Pk& (l&Pl&Slot) &Loc).
enough(Both:Ya5 final child rec/\Yuw final child rec).
{ split;[exact(proj1 Both)|split;[exact(proj2 Both)|]].
intros t Mt Eq.
split.
2:{ intro Loss.
exact(YhOP input ctxt s0 k lower op opened entry final parent kind msg fp sp child rec ret
D M Reach Mo Arena Act Cur Kind Msg Fp Sp Open G Keep Hit E R Fr Gap Low Ptr Mode U P Time Run Seed(YgNY t final Eq Loss)). }
pose proof(f_equal fst Eq:memory t=memory final)as Mem.
split.
- apply(Yns final t child rec Pk(Yz6 final t(YQ _ _ _ _ Run Men)Mt)).
+intros low Al;rewrite(f_equal snd Eq:globals t=globals final);exact Al.
+intros a _;now rewrite Mem.
- split.
+exists l;split;[|unfold Yj;rewrite Mem;exact Slot].
intros b cap B C;unfold Yj in B,C;rewrite Mem in B,C;exact(Pl b cap B C).
+intros a A;exact(Loc a(Y53 final t child rec a Pk ltac:(intros;now rewrite Mem)A)). }
refine(YhOW input ctxt s0 k lower entry final child rec ret msg D M Hit(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))E R Fr Gap Low Ptr Mode U P Time Run _ _).
- destruct Placed as(b&h&n&f&top&W).
exists b,h,n,f,top;rewrite !Fields by(cbn;tauto);now rewrite G.
- destruct Bank as(b&n&top&W).
exists b,n,top;rewrite !Fields by(cbn;tauto);now rewrite G.
Qed.
End Qc0M.
Module Qc0N.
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
Import Qbd9 Qc0D Qc0E QQF QbfQ QbfT QbfS QY QT Qk5 Qa2 QU Qgq Qh5 Qb0 QZ QbD Qap QjW Qbg QaF QV7 QtM QQ QbS QiZ Qgp Qx9 Qo1 Qab Qai Qbl Qpa Qj4 QJ Qac Qah Qby QEb Qkl Qaa QN QG Qxv Qks Qae QQ1 Qau Qc0F QDm Qc0M Qaj Qcx QiW QcZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhOb input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YbLu(set_clock k s0)t r/\
(forall c,YF t c ->YhOX t c r) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory t)r 56)).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjo ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhOI s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhOL Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YdBg Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&SavedFp&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Observed:(YiC entry msg \/Yyw entry child cr msg) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yd1 entry final child cr).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiC entry msg).
{ exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgeP input ctxt s0 k entry final child cr msg out D(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_&CurF&Watch&_).
exact(conj(or_introl Q)(conj CurF Watch)).
- assert(Q:Yyw entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygk4 input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_&CurF&Watch&_).
exact(conj(or_intror Q)(conj CurF Watch)). }
destruct Observed as(Mode&CurF&Watch).
assert(SavedCell:Yj entry cr 56=panSem.Word fp).
{ apply SavedFp;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
intros r Rr;rewrite(f_equal snd Final:globals t=globals final),CurF in Rr;injection Rr as<-.
split.
{ refine(YhOM(set_clock k s0)site ready entry final t child cr(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Root R)_ Slots Saved SavedFp Gap Watch(f_equal fst Final)).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Run Launch).
pose proof(evaluate_clock _ _ _ _ Launch);lia. }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
assert(Same:forall a,~Qmv.YI1 cr a ->memory entry a=memory opened a).
{ intros a A;rewrite Keep by exact A;now rewrite(f_equal memory AF:memory ready=memory opened). }
pose proof(YhOa input ctxt s0 k lower en opened entry final ev(n2w 1)msg fp msg _ child cr out
D Init(Yn _ _ _ _ _ _ Root LocalOpen)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Gentry Same(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr Mode U Pairs ltac:(lia)Body)as St.
pose proof(YhOZ final t child cr Final St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as ActiveEnd;unfold YF in A,ActiveEnd;rewrite ActiveEnd in A;now injection A as<-. }
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(theWord(Yj t cr 56)))).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4Y child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yj in SavedCell;rewrite SavedCell;exact Fp.
Qed.
End Qc0N.
Module Qc0O.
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
Import Qc0B Qbw3 Qc0N Qbvk QbfQ Qb0 QZ Qap QbK QQ Qai Qpa QJ Qby QN QG Qks Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhOc input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yad s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory t)r 56)) /\
YhOB t ev(Yaa(memory t)r 56).
Proof.
intros D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run(fp&Ptr&Base&Len&Fit)r Cur.
pose proof(proj2(proj2(YhOb input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run r Cur)))as Mark.
split;[exact Mark|];rewrite Mark in Ptr;injection Ptr as<-.
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ destruct Mode as[Quiet|Rows].
- exact(YhGp input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap Stack Quiet Run).
- exact(YhHK input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U Pairs Time Run). }
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Fields:forall i,i<=40 ->Yaa(memory t)ev i=Yaa(memory s)ev i).
{ intros i Bound;unfold Yaa;f_equal;apply Keep;[rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia. }
unfold YhOB;rewrite !Fields by lia;auto.
Qed.
End Qc0O.
Module Qc0P.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import string.
Import Qix Qkp QB9 Qax QaJ Q4N Qsc Qco QaM Qaf Qao QJ QN Qks Qau.
Open Scope N_scope.
Import Parameters.
Local Opaque Yh guestAst evaluate.
Definition YhOd(p:prog 64):bool:=match p with|Dec k _ _ _=>bool_decide(k=strlit "empty")
|DecCall k _ _ _ _=>bool_decide(k=strlit "child_mark")
|_=>false end.
Example cursor_excluded:forallb(YaG YhOd Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Reach.
Context {F:Type}(start:state 64 F)(lower floor:N).
Let root:=YA.
Hypothesis Code:code start=Yh.
Hypothesis Arenas:forall p s args,reached root start p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s.
Let AtFloor(s:state 64 F):=Y9V floor(globals s).
Let Valid p(s:state 64 F):=Yqq p/\(lower<=clock s ->AtFloor s).
Let Closed p:=excludes_site YhOd Yl4 p=true.
Lemma YhOe p s q u:reached root start p s ->Yqq p ->child_run p s q u ->YXT(Y9V floor)lower q u.
Proof.
intros Site Pure Edge;destruct(YbLP p s q u Edge(YP _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(Yg6b root start Code fp_dispatch_root floor lower Arenas(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Yg6a root start Code fp_dispatch_root floor lower Arenas p s q u Site Writer).
Qed.
Lemma YhOf p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->AtFloor u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YAr _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YhOe _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YhOe _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YhOe _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YhOe _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YhOg:AtFloor start ->Yqq root ->forall p s,reached root start p s ->YhOd p=true ->lower<=clock s ->AtFloor s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YhOf _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(Yer YhOd Yl4 cursor_excluded _ _ _ _ _ _ C Enter(YbLR f W)).
+right;exact(YDu YhOd Yl4 cursor_excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaU YhOd Yl4 cursor_excluded p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.
Theorem YhOh {F}(s t:state 64 F)lower p old fresh:code s=Yh ->
(forall q u args,reached YA s q u ->YN q(strlit "frame_mem_alloc")args ->lower<=clock u ->Y8 u) ->reached YA s p t ->(p=Ybo \/p=nonce_tail false) ->lower<=clock t ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fresh) ->w2n old<=w2n fresh.
Proof.
intros M A R Case Time H T.
destruct(YhOg s lower(w2n old)M A(ex_intro _ old(conj H(N.le_refl _)))dispatch_directly_safe
p t R ltac:(destruct Case as[->| ->];reflexivity)Time)as(fp&Ptr&Bound).
rewrite T in Ptr;injection Ptr as<-;exact Bound.
Qed.
 
End Qc0P.
Module Qc0Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkp Qc0B Qc0P QB9 Qax QaJ Q4N Qbk Qaf Qao QAn QJ Qby Qaa QN Qks Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
 
Definition YhOi(d y:S)parent rec lower:Prop:=exists p a q z t v,
(p=Ybo \/p=nonce_tail false) /\reached YA d p a/\lower<=clock a/\
(q=Ybo \/q=YfK) /\reached YA d q z/\
evaluate(q,z)=(Some(panSem.Return v),t) /\lower<=clock t/\globals y=globals t/\
let mark:=Yaa(memory y)rec 56 in
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord mark) /\
FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord mark) /\YhOB y parent mark.
Lemma YhOj(d y:S)parent rec lower old top:code d=Yh ->
(forall q u args,reached YA d q u ->YN q(strlit "frame_mem_alloc")args ->lower<=clock u ->Y8 u) ->YhOi d y parent rec lower ->FLOOKUP(globals d)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->let mark:=Yaa(memory y)rec 56 in w2n old<=w2n mark<=w2n top/\YhOB y parent mark.
Proof.
intros M A(p&a&q&z&t&v&P&At&Time&Q&Site&Run&Late&Exit&Old&Mark&Saved)Ptr End.
split;[split|exact Saved].
- exact(YhOh d a lower p old _ M A At P Time Ptr Old).
- rewrite Exit in End.
assert(Ex:excludes_site Yg6U Yg6V q=true)by(destruct Q as[->| ->];vm_compute;reflexivity).
assert(Safe:Yqq q)by(destruct Q as[->| ->];intros k In;vm_compute;reflexivity).
destruct(Yg6c q z(YP _ _ M _ _ Site)Ex Safe(w2n(Yaa(memory y)rec 56))lower(fun node u args Sub=>A node u args(Yn _ _ _ _ _ _ Site Sub))_ t Run Logic.I Late(ex_intro _ _(conj Mark(N.le_refl _))))as(fp&Fp&Le).
rewrite End in Fp;injection Fp as<-;exact Le.
Qed.
End Qc0Q.
Module Qc0R.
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
Import QkF Qc0O Qc0B Qc0Q QbrD QbfQ Qdb Qb0 QaJ Qap QbV QaF QbK QQ QbO Qai Qpa Qao QJ Qah QN QG Qks Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhOk input ctxt s0 k lower(d s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->reached YA d Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yad s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YhOi d t ev r lower.
Proof.
intros D Root Site M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur.
destruct(YhOc input ctxt s0 k lower s t ev rec D Root M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur)as(Mark&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
exists Ybo,s,Ybo,s,t,(ValWord(n2w 1)).
refine(conj(or_introl eq_refl)(conj Site(conj(N.le_trans _ _ _ Time Le)(conj(or_introl eq_refl)(conj Site(conj Run(conj Time(conj eq_refl(conj Mark(conj Mark Saved)))))))))).
Qed.
Lemma YhOl(d t u:S)parent rec lower:Yy u=Yy t ->YhOi d t parent rec lower ->YhOi d u parent rec lower.
Proof.
intros Eq(p&a&q&z&last&v&P&At&Time&Q&Site&Run&Late&Exit&Rest).
exists p,a,q,z,last,v;refine(conj P(conj At(conj Time(conj Q(conj Site(conj Run(conj Late _))))))).
split;[rewrite(f_equal snd Eq:globals u=globals t);exact Exit|].
unfold YhOB;rewrite(f_equal fst Eq:memory u=memory t);exact Rest.
Qed.
Lemma YhOm(start s d y:S)parent prev tail lower:code d=Yh ->globals d=globals s ->
(forall q u args,reached YA d q u ->YN q(strlit "frame_mem_alloc")args ->lower<=clock u ->Y8 u) ->YbS start s ->YTj start y ->YaM s parent prev tail ->Yly s y parent prev ->
(forall ev,YF y ev ->Yad y ev) ->
(forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->w2n old<=w2n top) ->
(~YF y parent ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->YhOi d y parent rec lower) ->YbS start y.
Proof.
intros M Eq Ar Bank Live Chain(Obs&Len&Case)Pl Mono Capture.
destruct Case as[(E&C&_) | (child&rec&kind&msg&E&C&Fr&Gap&High&NZ&Link&_)].
- refine(YhOC start s y parent prev tail parent prev Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;left;exact(conj eq_refl(conj eq_refl(Mono old top A B))).
- refine(YhOC start s y parent prev tail child rec Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;right;exists kind,msg;split;[exact NZ|split;[exact Link|]].
assert(Diff:~YF y parent).
{ destruct Bank as(e&r&frames&root&stack& ((A0&R0&_) &_) &Nest&_).
destruct Chain as(A1&R1&_).
unfold YF in A0;rewrite A1 in A0;injection A0 as<-;rewrite R1 in R0;injection R0 as<-.
destruct(YaN _ _ _ Nest)as((_&Sep&_) &_).
intro Same;unfold YF in E,Same;rewrite E in Same;injection Same as ->;lia. }
exact(YhOj d y parent rec lower old top M Ar(Capture Diff rec C)ltac:(now rewrite Eq)B).
Qed.
End Qc0R.
Module Qc0S.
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
Import QkF Qc0R Qc0Q QbrE QbrD Qdb QT QU Qe5 QaJ Q4N Qap QbV QaF Qf1 QbK QQ Qbk QaE Qao QJ Qac Qa9Q Qil QN QGf Qat Qgx Qau QDm QaV QY QbS Qc0M.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOn(start d y:S)rec:=forall t,memory t=memory y ->clock t<=clock(snd(evaluate(YA,d))) ->YbLu start t rec.
Lemma YhOo(start d y mid:S)rec p h r:reached YA d p h ->evaluate(p,h)=(r,mid) ->memory y=memory mid ->YbLu start mid rec ->YhOn start d y rec.
Proof.
intros Visit Run Mem Pair t E Time.
pose proof(YaO _ _ _ _ Visit)as H;rewrite Run in H;cbn[snd]in H.
apply(YbLv start mid t rec Pair ltac:(lia));unfold Yj;now rewrite E,Mem.
Qed.
Definition YhOp(start d y:S)ev lower:Prop:=
~YF y ev ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->YhOi d y ev rec lower/\YhOn start d y rec/\
(forall c,YF y c ->YhOX y c rec).
Theorem YhOq op(start a out:S)ev rec lower:List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(panSem.Return r),y) ->Yly a y ev rec/\YhOp start a y ev lower) ->
(forall h y exn,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yq5 a y ev rec) ->evaluate(YA,a)=(None,out) ->Yly a out ev rec/\YhOp start a out ev lower.
Proof.
intros Kind Fetch M Fe Gap Success Failed Call.
pose proof(reached_root YA a)as Site.
split.
- exact(Yh7k op YA a a out ev rec Kind Site Fetch M Fe Gap(fun h y r V E R=>proj1(Success h y r V E R))Failed Call).
- set(en:=YaZ a(n2w op)).
pose proof(YiN YA a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
+destruct(YzH YA a en z op _ _ rv(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YhOp start a(Yl z)ev lower).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
+destruct(YzG YA a en z op _ _ exn(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Bad:Yq5 a z ev rec).
{ change(Yq5 a(Yl z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnS entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
intros No;exfalso;apply No;change(YF(Yl out)ev);rewrite End.
change(YF u ev);unfold YF;rewrite Keys by(now left);exact Ez.
Qed.
Definition YhOr(start s y:S):=
(forall e,YF s e ->~YF y e ->forall r,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord r) ->YbLu start y r/\
(forall c,YF y c ->YhOX y c r)) /\
(YTj start y ->(forall e,YF y e ->Yad y e) ->YbS start y).
Theorem YhOs op(start s a out y:S)ev rec tail lower:YbS start s ->clock y<=clock out ->YaM s ev rec tail ->Yl a=Yl s ->Yl y=Yl out ->
(forall p u args,reached YA a p u ->YN p(strlit "frame_mem_alloc")args ->lower<=clock u ->Y8 u) ->lower<=clock out ->List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(panSem.Return r),y) ->Yly a y ev rec/\YhOp start a y ev lower) ->
(forall h y exn,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yq5 a y ev rec) ->evaluate(YA,a)=(None,out) ->YhOr start s y.
Proof.
intros Bank Bound Chain E End Ar Time Kind Fetch M Fe Gap Success Failed Call.
destruct(YhOq op start a out ev rec lower Kind Fetch M Fe Gap Success Failed Call)as(Result&Switch).
assert(Sw:YhOp start a y ev lower).
{ change(YhOp start a(Yl y)ev lower);rewrite End;exact Switch. }
split.
{ intros e A;pose proof(proj1 Chain)as B;unfold YF in A,B;rewrite B in A;injection A as<-.
intros No r Cur;destruct(Sw No r Cur)as(_&Origin&Ready);split;[|exact Ready];apply(Origin y eq_refl);rewrite Call;exact Bound. }
intros Live Pl.
refine(YhOm start s a y ev rec tail lower(proj1 M) (f_equal globals E)Ar Bank Live Chain _ Pl _ _).
- change(Yly(Yl s)(Yl y)ev rec);rewrite<-E,End;exact Result.
- intros old top Ptr Top.
rewrite<-(f_equal globals E:globals a=globals s)in Ptr.
rewrite(f_equal globals End:globals y=globals out)in Top.
destruct(Yg6d a out(w2n old)lower None(proj1 M)Ar Call Logic.I Time(ex_intro _ old(conj Ptr(N.le_refl _))))as(fp&F&FloorEnd).
rewrite Top in F;injection F as<-;exact FloorEnd.
- intros No r Cur;exact(proj1(Sw No r Cur)).
Qed.
End Qc0S.
Module Qc0T.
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
Import QkF QbuD Qp6 Q6P QfP Qoc Qwc Q8Y Qbaj Qyq Qdb Qar QT Qav Qes Qan QaJ FrameIterationWork Qba Q4N QbZ QbV QaF Qf1 QbK QcM QaD QoT Qbx Qa1 QQ QaK Qa6 QbO Qcg Qab Qai Qao QJ QaV Qac Qaa QN QG Qaz Qau.
Import Qc0S QbS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhOt lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->YkE x ->evaluate(YU,dec_clock x)=(None,y) ->YUc(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybk(Ya0(dec_clock x))pc) ->reached YU(dec_clock x)YA en ->Yl en=Yl x ->List.In(w2n b)[240;241;242;244;245;250] ->YaM x ev rec tail ->Yad x ev ->reached YA en(Yi(YaA(w2n b)))h ->Yl h=Yl en ->evaluate(Yi(YaA(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) ->YhOp start en z ev lower) ->YhOr start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena(base&credit& (_&e&q&A&_&Al&_) &_)Run(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)Rule.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buffer&_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
assert(C:YaM x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof(Yhq x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path(Yck head x Pr)))).
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Disp.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Disp))as EndTime.
rewrite Call in EndTime;cbn[snd]in EndTime.
refine(YhOs(w2n b)start x en u y ev rec tail lower Bank(Ya6 _ _ _ _ _ _ _ _ Site Run Call)C eq_refl End _ EndTime
Bytes Fetch Mx Fr Gap _ _ Call).
{ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Equal;exact(Yae _ _ _ D)).
exact(Yg6W start st p lower M Base U P Alc(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Disp Sub))Low). }
all:intros h z v Hit H Body;pose proof(YhE8 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out.
- exact(conj Out(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body(ex_intro _ v eq_refl))).
- exact(Out eq_refl).
Qed.
End Cleanup.
End Qc0T.
Module Qc0U.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0m Qhe QblE Qbei Qbem QBp QRw QblF QB9 Qee Qb6 Qar QY Qgw QT QU Qb0 QaJ Qap Qbg QaD QQ Qa6 Qab QJ Qac Qaa Qm3 QN QdC QaF QG Qaz Qbf QmH QIy Qbcq QZ.
Import lemmas.
Import QQG QbK QFy Qaj Qby QbS QN8 QDm Qbem QBp.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem YhOu input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,YgiD t r stop o/\
reached(creation_body second)h(nonce_tail false)after/\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Ya after(strlit "sender_address")sender/\Ycv bs tx msg fence first after sender/\
Ya after(strlit "contract_address")ca/\Ycb after bs tx msg fence first ca/\
Yaz s ev rec/\
Yad after ev/\record_words s after rec/\Ypo s after ev/\
Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back&_& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&_&entry&after&stop&sender&Witness&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVp prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(YgiF _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p&c&_&_&Original&Old&_&_&_&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_).
pose proof(proj1 Pre)as(E0&C0&_);pose proof(proj1 Old)as(E1&C1&_).
unfold YF in E0,E1;rewrite E0 in E1;injection E1 as<-;rewrite C0 in C1;injection C1 as<-.
split;[exact Original|].
split.
{ destruct(proj1(proj2 LiveU))as(ptr&Name&Base&Len&Fit).
destruct Witness as(_&Mark&_&_&v&fin&RunC&BackC).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Mark)))))as Me.
exists ptr;split.
- rewrite(f_equal globals BackC:globals after=globals fin).
rewrite(Ygi0 entry fin guestFn_modify_state_commit v(proj1 Me) (or_intror(or_intror eq_refl))RunC(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(Keep:forall i,i<=40 ->Yaa(memory after)ev i=Yaa(memory entry)ev i).
{ intros i Small;unfold Yaa;rewrite High;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Keep by lia;exact(conj Base(conj Len Fit)). }
split.
{ intros i I;unfold Yj.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up)i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_&_&_&_&Hi) &_);exact(Hi q H). }
exact(YgwA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender
D Site(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))SK Before After HighGap Fr Gap Witness LiveU Stack High(proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem YhOv input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->mapped h ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,YgiD t r last o/\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after YU1 site/\
Yqp o/\evaluate(YU1,site)=(o,last) /\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj after ev 168/\Yj site m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Ycv bs tx msg fence first after sender/\Ycb site bs tx msg fence first ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Yaz s ev rec/\
Yad after ev/\record_words s after rec/\Ypo s after ev/\
Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhOu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yghu a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiK x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Sp(conj Fp Family))))))))).
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yi0 a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
Theorem YhOw input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->mapped h ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yl t=Yl fin/\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
(evaluate(creation_body second,h)=(r,t) ->YbLq start t sp fp) /\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after(Yi guestFn_start_child)en/\
Yqp o/\evaluate(Yi guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\
Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiZ en YfI/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\
Yj en m 152=Yj after ev 168/\Yj en m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Ycv bs tx msg fence first after sender/\Ycb en bs tx msg fence first ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Yaz s ev rec/\
Yad after ev/\record_words s after rec/\Ypo s after ev/\
Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhOv input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YgiM site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split.
{ intro Full.
pose proof(Yn _ _ _ _ _ _ Path Next)as Sub.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Via Sub))as Here.
exists(panLang.Call(Some(None,None))(strlit "start_child")create_args),site,create_args.
split;[eapply reached_child;[exact Here|apply seq_left_run]|].
split;[split;reflexivity|split;[|exact(conj Ms Fs)]].
pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Full Tail).
pose proof(evaluate_clock _ _ _ _ Tail);lia. }
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(Yca site en bs tx msg fence first ca(Ya4 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qc0U.
Module Qc0V.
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
Import QmH Q0m Qhe QblE Qbea QblI QblF Qc0U QbK Qbk4 QO1 Qbet QblJ QCd QB9 Qee QIy Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QFy QaD QQ Qa6 Qab Qai QAn QJ Qac Qaa Qm3 QN QkC QdC QG Qaz Qbf QN8 QDm Qbem QBp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhOx input ctxt initial k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(YA,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->exists a z last ev rec ca sender sp fp m v,
(evaluate(creation_body second,h)=(r,t) ->YbLq boot t sp fp) /\
reached(creation_body second)h(nonce_tail false)a/\
reached YA d YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
Yl t=Yl last/\mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "child_mem_mark")fp/\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log builder msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
Yaz s ev rec/\Yad a ev/\record_words s a rec/\Ypo s a ev/\
Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb/\
Ygty s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhOw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&Pair&At&Next&Flow&Run&Cm&Kind&Ca&Mark&MemoryMark&Off&Size&Scalars&Low&Bound&Room&_&Gl&From&Cell&_&_&Outside&Fr&Gap&Stack&T&Sender&K&Sp&Fp&Orig&Placed&Saved&Above&Watch&Step).
destruct Result as[(rv&w&Value&Ret)|(ex&Err&Same)];[|congruence].
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygii en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(Yghz en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(fault&Fail&_)|(v&depth&Done&_&_&Open&Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor(Yjj boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
exists a,z,last,ev,rec,ca,sender,sp,fp,m,v.
split;[exact Pair|].
split;[exact At|].
refine(conj Start(conj Eval(conj(eq_trans Back Exit)(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _)))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact MemoryMark]|split;[exact Fp|]].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;exact Fp|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Ca]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
refine(conj Orig(conj Placed(conj Saved(conj Above(conj(conj Watch Step)_))))).
exact(YgwJ input ctxt initial k sys d s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qc0V.
Module Qc0W.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbez QY Qgw QT Qa2 QU QQ Qmy QAn QJ Qac Qah QEb Qmv QN QN8 QDm Qbem QBp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhOy {F} root(start z t:state 64 F)m ca ev rec sp ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->YiZ z(strlit "csnap"::YfI) ->Ya z(strlit "child_mem_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start YfK z ->evaluate(YfK,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yi guestFn_frame_open)en/\Yl en=Yl z/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child/\
Yj entry cr 56=panSem.Word sp/\
(forall mark,Ya z(strlit "child_mark")mark ->Yj entry cr 48=panSem.Word mark) /\
(forall a,~YI1 cr a ->memory entry a=memory opened a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(Ygip root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y3g en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPg en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YQ _ _ _ _ Open Me)).
assert(Sr:YiZ ready(strlit "csnap"::YfI))by(unfold YiZ,Ya;rewrite L;exact Sc).
destruct(YdBg root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Ss&Sp&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
refine(conj(Sp sp _)(conj _(conj _(conj Call End)))).
- unfold Ya;now rewrite L.
- intros mark Wm;apply Ss;unfold Ya;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qc0W.
Module Qc0X.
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
Import QFa Q0m Qc0V Qyf QOy Qc0W QblF Qbf2 QOz QCd Qc0B Qc0Q QB9 Qbfl QbfT QbfS Qee Qb6 Qyq QeH Qar QY QT Qh5 Qes Qan QaJ QZ QbD Qbg QaF QbK QaD QQ Qa6 QbO Qai QAn QJ QaV Qac Qah Qby Qaa QN QG Qaz Qae Qbf Qau QN8 QDm Qbem QBp Qc0M Qaj Qcx QiW QcZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhOz input ctxt s0 k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(YA,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->forall root stack parent cont tail l,nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->exists a fp cr,reached(creation_body second)h(nonce_tail false)a/\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\Yaa(memory t)cr 56=fp/\
(evaluate(creation_body second,h)=(r,t) ->YbLu boot t cr) /\
(forall c,YF t c ->YhOX t c cr) /\
YhOi d t parent cr lower.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhOx input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&fp&m&v&Pair&Nonce&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Mark&Fp&Zp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&Placed&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YhOy YA d z last m ca ev rec fp v Mz Cm Kind Sc Mark Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&SavedFp&SavedSp&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Ygk4 input ctxt s0 k lower entry final child cr m out D U P TimeE(Yn _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yy _)Back:Yy t=Yy last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv&OldCur&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in OldEv,E0;rewrite OldEv in E0;injection E0 as<-.
rewrite OldCur in R0;injection R0 as<-.
exists a,fp,cr;split;[exact Nonce|split;[exact Fp|split]].
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- assert(LoadMark:Yaa(memory t)cr 56=fp).
{ change(theWord(Yj t cr 56)=fp);unfold Yj;rewrite Memory,
(Watch _(Y4Y child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yj in SavedFp;rewrite SavedFp;reflexivity. }
split;[exact LoadMark|].
split.
{ intro Run;exists sp,fp;split;[|split;[|exact(Pair Run)]].
- unfold Yj;rewrite Memory,(Watch _(Y4Y child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(SavedSp sp Sp).
- unfold Yj;rewrite Memory,(Watch _(Y4Y child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact SavedFp. }
split.
{ assert(Init:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Aop:Y8 op)by(change(Y8(Yl op));now rewrite E).
assert(Sm:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(now rewrite Ge).
assert(Fm:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(now rewrite Ge).
assert(Evop:YF op ev)by(unfold YF;now rewrite Ge).
assert(Low:w2n fp<=w2n m).
{ destruct Aop as(h0&f0&s1& (_&F&S1) &_&_&_&L&_).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord s1))in S1.
change(FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord f0))in F.
rewrite Fm in F;rewrite Sm in S1;injection F as<-;injection S1 as<-;exact L. }
pose proof(YGE op opened ev m fp m _ _ Mop Evop Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybp op m 120)Open)as CodeRoom.
pose proof(YhOa input ctxt s0 k lower op opened entry final ev(n2w 2)m fp m _ child cr out
D Init(Yn _ _ _ _ _ _ Site Path)Mop Aop ltac:(unfold Ybh;now rewrite Ge)Evop ltac:(exists rec;now rewrite Ge)Tag Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybp op m 120)CodeRoom Open G Other(Yn _ _ _ _ _ _ Site At)Act C Fc Link(or_intror Start)U P TimeE Call)as St.
pose proof(YhOZ final t child cr Exit St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-. }
exists(nonce_tail false),a,YfK,z,last,v.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Reach))as TL.
rewrite Eval in TL;cbn[snd]in TL.
assert(TA:lower<=clock a).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Via Nonce))as BeforeRun.
pose proof(evaluate_clock(nonce_tail false)a)as BoundA.
destruct(evaluate(nonce_tail false,a))as[o0 t0]eqn:Ea.
specialize(BoundA _ _ eq_refl);cbn[snd]in BeforeRun;lia. }
refine(conj(or_intror eq_refl)(conj(Yn _ _ _ _ _ _ Via Nonce)(conj TA(conj(or_intror eq_refl)(conj Reach(conj Eval(conj TL(conj(f_equal globals Back:globals t=globals last)_)))))))).
rewrite LoadMark;split;[exact Fp|split;[exact Zp|]].
destruct Placed as(ptr&Ptr0&Base&Len&Fit);rewrite Fp in Ptr0;injection Ptr0 as<-.
assert(Fields:forall i,i<=40 ->Yaa(memory t)ev i=Yaa(memory a)ev i).
{ intros i BoundI;unfold Yaa;rewrite AboveChild,High;try reflexivity;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhOB;rewrite !Fields by lia;auto.
Qed.
End Qc0X.
Module Qc0Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc0S QCV QZc QbbS QHs Q0m Qbl2 Qbl1 Qbkw QblF Qc0X Qbvo QB9 QbXw Qbfb QbfL Q8Y QbXy Qyq QbY4 QTl QY QT QbEZ Qkd Qd2 Qes Qan QaJ QZ FrameIterationWork QbD QbZ QaF QbK Q0E QaD Qgv QYH Qbn QaN QQ Qa6 QbO Qs5 Qab Qai QJ QaV Qac Qaa QN QG Qaz Qae.
Import Qc0M.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhP0:
~YF t ev ->YgvV s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y6j s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhP1(z:S):
(forall q,Yex ev rec q ->(forall i,List.In i YjD ->q<>(ev+n2w i)%w) ->YeF ev rec q ->cellP s ev rec q(memory s q) ->YkD s z bs tx msg fence first ev rec q) ->YrS z t ev ->YF t ev.
Proof.
intros Watch Tail.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y6j s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhP2 post last ca o:Ygvo s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->YrS after t ev) ->YF t ev.
Proof.
intros(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund.
refine(YhP1 post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhP3(s d h t:S)second r hp root stack parent cont tail l:Ygje bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YU s YA d ->Yl d=Yl s ->reached YA d(creation_body second)h ->Yl h=Yl s ->mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Yo s hp ->w2n hp<=scratchStart ->~YF t parent ->YgkT bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl pre ->Ygjd bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YF in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct(YhGt s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok(YYE pre parent))as(K&A).
apply Lost;change(YF(Yl t)parent);rewrite Back;exact A. }
destruct(YPv h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target Yjk[] (creation_body second)=Some(YCd second))by(destruct second;[exact create2_cut|exact YfZr]).
destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(Yz0 _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_&
(tail0&root0&stack0&_&_&hp1&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhP4(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let d:=Ybk(Ya0 s)pc in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeA bs tx msg fence first s ->Ygje bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YU s YA d ->reached YA d(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) ->YhOp start d t parent lower.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Ret Lost cr Cur.
assert(Flow:((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)))by now left.
pose proof(Yn _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(heap&Heap&_&Hi&_).
pose proof(YhP0 s t parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YhP3 bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l
Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact I|reflexivity]).
pose proof(Ygvs s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq(Ynu bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(YgwC s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
- exfalso.
destruct Hit as(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&Exec&EqPre&Origin&Entry&At&Outcome&Setup&Body&InnerFlow&Act&Fr&Gap&St&Caller&Visit&Read&Post&Tail&Exit&OldWatch&Warm&prior&ca&Cut&PriorLive&Hp&Align&Room&Limit&LocalKey&Clear&Alloc&Key&Alive&Nonce&Reject).
destruct Setup as(e&c&_&_&Stack&Live0&_).
pose proof(proj1 St)as(E&R&_);pose proof(proj1 Live0)as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-.
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YF in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
apply Lost.
exact(YhP2 s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap
Nest X Heap Hi _ last ca o Nonce Reject).
- destruct(YhOz input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness Ret
root stack parent cont tail l Nest X)as(a&fp&cr0&Reach&_&C&_&Pair&Ready&Keep).
rewrite Cur in C;injection C as<-;split;[exact Keep|].
split;[|exact Ready].
exact(YhOo start d t t cr _ _ _ Via Run eq_refl(Pair Run)).
Qed.
End Loss.
End Qc0Y.
Module Qc0Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc0S Qc0R Qbvo Qbdp Qbdr QTF QbXw Q7E QbfQ QbY7 QbXy QbY4 Qx7 QT Qb0 Qes QaJ QZ Qbp QbK Qaj Qbn QaN QQ QbS QbO Qbk Qs5 Qab Qai QJ Qah Qaa QN QG Qks Qae Qau Qc0N QaF Qc0M.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhP5 input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi f)h ->reached YA d(Yi f)h ->lower<=clock t ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(before_mark Yb0(Yi f),h)=(rr,pre) ->YaX rr ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall target u en,caller_path Yb0 target u(Yi f)h ->reached(Yi f)h Ybo en ->Yy en=Yy u ->YEx u en ->YAb en) ->evaluate(Yi f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
(forall pre,evaluate(before_mark Yb0(Yi f),h)=(None,pre) ->Yad pre ev) ->YhOp start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready Rows HRun Flow Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark Yb0(Yi f),h)=(rr,pre) ->YaX rr ->Yy pre=Yy en ->Yaz en ev rec).
{ intros pre en rr Pre L Data.
apply(Yep pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qs5.Yed s ev(ev+n2w 88)%w)as Own.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y6j s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark Yb0(Yi f),h)=(rr,pre) ->YaX rr ->YrS pre t ev ->YhOp start d t ev lower).
{ intros pre rr Pre L Tail.
destruct(YhGt s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
intro No;contradiction. }
assert(Ga:forall en mid rr,reached(Yi f)h Ybo en ->evaluate(Ybo,en)=(rr,mid) ->Y8 en).
{ intros en mid rr R Eval.
pose proof(Ya6 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(Ygg2 h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ exact(Reject t _ Early eq_refl(YYE t ev)). }
destruct(classic(YrS pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yi f)h Ybo en ->Y8 en).
{ intros en Here;destruct(evaluate(Ybo,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(YggH f h t r ev Kind Mh Flow Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0& (target0&Path0) &Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
intros _ cr Ct.
split.
2:{ pose proof(YhOo start d t mid cr _ _ _(Yn _ _ _ _ _ _ LocalHit Reach)Call(f_equal memory Back) )as FromRun.
rewrite(f_equal globals Back:globals t=globals mid)in Ct.
destruct(YhOb input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call cr Ct)as(Origin&ReadyChild&_).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(YhOZ mid t child cr(f_equal(@Yy _)Back) (ReadyChild child _)).
unfold YF in ActiveChild|-*;now rewrite(f_equal globals Back:globals t=globals mid)in ActiveChild. }
refine(YhOl d mid t ev cr lower(f_equal(@Yy _)Back)_).
refine(YhOk input ctxt s0 k lower d en mid ev rec D Root(Yn _ _ _ _ _ _ LocalHit Reach)
(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call _ cr _).
- unfold Yad;rewrite<-(f_equal fst Mem:memory pre=memory en),<-(f_equal snd Mem:globals pre=globals en).
exact(Pl pre Run).
- rewrite(f_equal globals Back:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qc0Z.
Module Qc0a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qbvr Qxo Qbvz QbbE Qbw0 QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QbfV Qee QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qgv Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG Qaz QAs Qam QbRO Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhP6 input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcB bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygcc s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhHE address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygk8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgZb s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb0(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)|].
exact(YhHF s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(YYB start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhGz start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(Pass(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc0a.
Module Qc0b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc0S QbdI Qoc Qc0Z QbdG Q1z QbbY QbdF QbfU Qyq QbVo Qbta Qdb Qar Qx7 QT Qan QaJ FrameIterationWork Qbp QaF Qf1 QbK Qaj Qwo QaD QoT Qk3 QQ QbS QbO Qab Qai QJ Qac Qaa QN QG Qaz Qau.
Import Qc0a QbxY QRi Q8Y Qea.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhP7 input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YeA bs tx msg fence first(dec_clock x) ->forall d op h t ret ev,reached YU(dec_clock x)YA d ->Yl d=Yl x ->
(op=241 \/op=242) ->reached YA d(Yi(YaA op))h ->Yl h=Yl d ->YF x ev ->evaluate(Yi(YaA op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->YhOp start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old
d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YNW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qk3.YjS(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Yj4 bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(before_mark Yb0(Yi(YaA op)),h)=(None,pre) ->Yad pre ev)).
{ intros pre Exec.
pose proof(YhP6(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec I
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhP5 input ctxt s0 k lower(dec_clock x)d h t(YaA op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P(Yn _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygei(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygk7(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygef(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Yged(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(Yga9(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(YhCk(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qc0b.
Module Qc0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc0S Qc0R Qbvo QTF QbXw QbY7 QbXy QbXx QT Qb0 Qes QaJ QZ QbK Qaj QEr Q8y Qbn QaN QQ QbS QjI QbO Qbk Qs5 Qab Qai QJ Qah Qk7 Qaa QN QG Qks Qae Qau Qc0N QaF Qc0M.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhP8 input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi f)h ->reached YA d(Yi f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(YdM(Yi f),h)=(rr,pre) ->YaX rr ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->evaluate(Yi f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) ->
(forall pre,evaluate(YdM(Yi f),h)=(None,pre) ->Yad pre ev) ->YhOp start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(YdM(Yi f),h)=(rr,pre) ->YaX rr ->Yy pre=Yy en ->Yaz en ev rec).
{ intros pre en rr Pre L Data.
apply(Yep pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qs5.Yed s ev(ev+n2w 88)%w)as Own.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y6j s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Ga:forall en mid rr,reached(Yi f)h Ybo en ->evaluate(Ybo,en)=(rr,mid) ->Y8 en).
{ intros en mid rr R Eval.
pose proof(Ya6 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(YkC(Yi f))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target Yhd[] (Yi f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as(value& ->);intros Pl No cr Ct.
- destruct(YfSq op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A&Cur& (empty&Empty) &_).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exfalso;apply No.
refine(proj2(YhGt s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_)).
exact(YgSh h pre en mid post fin t f ev flag value Mh Prefix Data R(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(Yn _ _ _ _ _ _ Hit R)as Reach.
split.
2:{ pose proof(YhOo start d t mid cr _ _ _(Yn _ _ _ _ _ _ LocalHit R)E(f_equal memory Eq) )as FromRun.
rewrite(f_equal globals Eq:globals t=globals mid)in Ct.
destruct(YhOb input ctxt s0 k lower en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ R HRun E))E cr Ct)as(Origin&ReadyChild&_).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(YhOZ mid t child cr(f_equal(@Yy _)Eq) (ReadyChild child _)).
unfold YF in ActiveChild|-*;now rewrite(f_equal globals Eq:globals t=globals mid)in ActiveChild. }
refine(YhOl d mid t ev cr lower(f_equal(@Yy _)Eq)_).
refine(YhOk input ctxt s0 k lower d en mid ev rec D Reach(Yn _ _ _ _ _ _ LocalHit R)
(path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P _ E _ cr _).
+exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ R HRun E)).
+unfold Yad;rewrite<-(f_equal fst Data:memory pre=memory en),<-(f_equal snd Data:globals pre=globals en).
exact(Pl pre Prefix).
+rewrite(f_equal globals Eq:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qc0c.
Module Qc0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc0S QbcV Qoc QbYH QbcX Qc0c QTS Qyq QbVo Qdb Qar QT Qan QaJ FrameIterationWork QaF Qf1 QbK Qaj Qwo QaD QoT QQ QbS QbO Qab Qai QJ Qac Qk7 Qaa QN QG Qaz Qau.
Import Qc0a QbxY QRi Q8Y Qea.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhP9 input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YeA bs tx msg fence first(dec_clock x) ->forall d op h t ret ev,reached YU(dec_clock x)YA d ->Yl d=Yl x ->
(op=244 \/op=250) ->reached YA d(Yi(YaA op))h ->Yl h=Yl d ->YF x ev ->evaluate(Yi(YaA op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) ->YhOp start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old
d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(YdM(Yi(YaA op)),h)=(None,pre) ->Yad pre ev)).
{ intros pre Exec.
pose proof(YhJu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre(YaA op)None ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec I
Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder(proj1(proj2 Old)))))as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhP8 input ctxt s0 k lower(dec_clock x)d h t(YaA op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P(Yn _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygca input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgTW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgTG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(YaA op)pre r _ eq_refl(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
Qed.
End Setup.
End Qc0d.
Module Qc0e.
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
Import QkF Qc0T Qc0Y Qp6 Q6P QfP Qoc Qc0b Qwc Qc0d QbfL Q8Y Qbaj Qyq QbVo Qdb Qar QT Qes Qan FrameIterationWork Qba QaF Qf1 QbK QcM QaD QoT Qbx Qa1 QQ QaK Qa6 Qcg Qab Qai QJ Qaa QN QG Qa8 Qaz Qau.
Import Qc0S QbS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhPA lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->YkE x ->evaluate(YU,dec_clock x)=(None,y) ->YUc(dec_clock x)y ->YhOr start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch.
refine(YhOt start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Run Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank|-*.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Qother].
{ exact(YhP9 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev Site Frame Quiet Hit H(proj1 C)Body Flow). }
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Pother].
{ exact(YhP7 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev Site Frame Value Hit H(proj1 C)Body(or_introl Flow)). }
assert(Cases:List.In(w2n b)[240;245])by(cbn[List.In]in Kind|-*;intuition congruence).
destruct Pc as(pc& ->).
assert(Cre:exists second,YaA(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Cases as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
pose proof(Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(Yjj _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ygjf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof Bank as(e&q&rest&root&stack&Live&Nest&Spill&_).
destruct C as(E&R&Chain).
pose proof(proj1 Live)as(Act&Cur&_).
unfold YF in Act;rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
pose proof(YlC x ev rec _ Spill _ Chain)as Same;injection Same as<-.
pose proof(Yhq x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
exact(YhP4 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
(dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower
D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow).
Qed.
End Cleanup.
End Qc0e.
Module Qc0f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHK QGF QT QU QbEY QaJ Qf1 QaU QbEV QQ Qbk QaE QJ Qac Qil QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhPB(s u:S)op:let Q:=@YF3 HostMemory.HostMemory in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YdeS t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
exact(Yfg0 s z u exn Mz(YdeS t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))Handler).
Qed.
End Qc0f.
Module Qc0g.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q1z QRi QbxY QIy Qyq QGF QbDL Qpi QbHG Qar QT Qfa Qb0 Qan Qap QbK QEr QaD QaU Q8y Qbn Qk3 QaN QQ QjI Qa6 Qab Qai Qpa QJ QaV Qac Qah Qk7 QN QG Qaz Qks Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhPC x ev rec:Live ev rec(ev+n2w 112)%w x ->YiQ x ev rec.
Proof. intros(((_& (St&_) &_) &_) &Buf&_);exact(conj St Buf). Qed.
Lemma YhPD input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Qr:=@YF3 HostMemory.HostMemory in(forall pre en mid,evaluate(YdM(Yi f0),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi f0)h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Qr mid) ->Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YhJu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Args:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaO _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(YfSq op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ change(YF3(Yl t));rewrite(One Yes).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(YsA pre en ev rec(eq_sym Data)(YhPC pre ev rec LiveP))as Ben.
destruct(YfSo en mid ev rec flag(path_mapped _ _ _ _ Mh R)Fr Ben E No)as(_&Bmid).
pose proof(YsA mid post ev rec(f_equal Yy Fp)Bmid)as Bpost.
pose proof(Ysz QEr.after_started post fin ev rec 1 _ started_tail_checked Mp Fr Bpost Tail I)as Bfin.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YsA fin t ev rec(f_equal Yy Exit)Bfin).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfSr op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YhPC t ev rec(proj1(Prefix t _ Early eq_refl))). }
pose proof(YsA pre en ev rec(eq_sym Data)(YhPC pre ev rec(proj1(Prefix pre None Run I))))as Ben.
pose proof(Yffu en mid ev rec exn(path_mapped _ _ _ _ Mh R)Fr Ben E)as Bmid.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YsA mid t ev rec(f_equal Yy F)Bmid).
Qed.
End Loss.
End Qc0g.
Module Qc0h.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QbK QQ1 Qj4 Qpa Qac Qah QadU QBt QdV Qfq Qb43 Qdv.
Theorem YhPE input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydc s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en opened child,reached Ybo s(Yi guestFn_frame_open)en/\reached QG.entry_call start(Yi guestFn_frame_open)en/\evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\Yad opened child/\w2n child+280<=w2n ev/\
YQa opened child 168 264/\YQa opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya5 opened child childrec) /\(Yet opened bs pl rows n bo arr tx log builder rootmsg fence first/\Ydc opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\
exists ready endcall rv,reached Ybo s Qgw.YmI ready/\Yl ready=Yl opened/\Qgw.YiZ ready(strlit "csnap"::Qgw.YfI) /\evaluate(Qgw.YmI,ready)=(Some(panSem.Return rv),endcall) /\Yy t=Yy endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yj ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Ymd s ->YiC ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Yez input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdF8 s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
destruct(YdFD Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:Yaa(memory en)msg 152=Yaa(memory s)ev 168).
{ unfold Yaa;rewrite Mem;unfold Yj in Addr;rewrite Addr;reflexivity. }
assert(B:Yaa(memory en)msg 160=Yaa(memory s)ev 176).
{ unfold Yaa;rewrite Mem;unfold Yj in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbD _ _ _ _ Reach),(YbD _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(exact(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yqo en)by(exact(Yez input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YVm en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yd1U input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M
ltac:(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40) (Ybp en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
destruct(YdbP en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split;[exact Buffer|split]]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(Ytt _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yy _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yj(Yl ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiC(Yl ready)msg);rewrite AF;change(YiC opened msg).
apply(YdEv site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbD _ _ _ _ LocalOpen),(YbD _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yy _)AF)as Frozen;change(Yy ready=Yy opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbI key _(Ybx key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
split.
{ apply(YesY s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YdEs s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yo in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End Qc0h.
Module Qc0i.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QaF Qmv Qaco Qgw MessageFields QdZ Qb5 QdV.
Import QmH Qk9 Qfq QbK Qd3.
Lemma YhPF {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start YmI s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yad s child ->Ya5 s child rec ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first child a b ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yi guestFn_frame_start)en/\mapped en/\
Yad en child/\Ya5 en child rec/\(Yet en bs pl rows n bo arr tx log builder msg fence first/\Ydc en bs pl rows n bo arr tx log builder msg fence first child a b) /\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yy t=Yy last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap Buffer(Ev&Cur&Empty&Stack)Ix G Keys Run.
destruct(YdBf root start s t rec ret Site M Cur Keys Run)as(en&last&out&R&Me&Gl&_&_&Keep&Body&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off&Size& ->);rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya5 en child rec).
{ split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&fp&top&Base&Height&Cap&Rest);exists base,sp,cap,fp,top.
unfold Yj in*;rewrite !Header by lia;rewrite Gl;auto. }
assert(Buf:Yad en child).
{ apply(YiV s en child);[now rewrite Gl| |exact Buffer].
intros i I;apply Header;unfold YmO in I;lia. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact Buf|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]]].
split.
{ apply(YSu s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(YdEs s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yo in*;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold Yaa;rewrite Header by lia;reflexivity.
- unfold Yaa;rewrite Header by lia;reflexivity.
Qed.
End Qc0i.
Module Qc0j.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QQ1 Qpa Qj4 QbDQ QbFA QO7 Qfq Qc0h Qc0i QbK Qd3.
Theorem YhPG input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydc s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybo s(Yi guestFn_frame_start)head/\
YH child/\Yad head child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yet head bs pl rows n bo arr tx log builder rootmsg fence first/\Yg5 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\
evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yy t=Yy last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymd s ->YiC head(Yaa(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YhPE input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en&opened&child&_&_&Open&Active&Fr&Bo&SeparatedRanges&_&_& (cr&Low&Gap&Stack) & (Io&Rows) &ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yik opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YhPF Ybo s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site After))Fr Low Gap(Yem opened ready child(f_equal(@Yy _)AF)Bo)St(YKV opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head&last&out&R&Map&Bh&S& (Ihead&Gout) &Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj Bh(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_)))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Yaa(memory head)child 112=cm).
{ unfold Yaa;rewrite HighHead.
- unfold Yj in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdEv ready head cm(w2n child)Room ltac:(lia));[rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End Qc0j.
Module Qc0k.
Import QbBO.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qv4 QgC QxP QiF QIv QoJ Qq6 ShaEffect RmdEffect QAg QAz QIK Qfb QdT QCA QGk QG9 QHK QvF Qap Qnr QG QJ Qao Qaf QN QT QQ Qad Qae Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition omitted3:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:forallb(fun f=>YyA f||memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits:forallb(fun r=>forallb(fun f=>YeTJ isW3(QgC.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yh.
Local Lemma batch3_helper_cases f:isW3 f=true ->YyA f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yru in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yru;exact Other.
- apply Yru in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->YoT r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example YpM:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YhPH input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller r args(QgC.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(YfIU isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y9f isW3 wreq3 spT3 _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)YpM(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YeSL r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeSN r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeSO r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfIV s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeTq r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeTr r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YeTL isW3(QgC.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qc0k.
Module Qc0l.
Import QbBO.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QgC Qv4 QY2 QxP QiF QBB QIv QoJ Qq6 QCA QG9 QHK QvF Qap QG QJ Qao Qaf QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Example batch1_call_check:forallb(fun r=>YRZ isW1(QgC.bodyof r)(rootS r)YyA)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check:YRZ isW3(QgC.bodyof b2R)b2S YyA=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable r:In r closed ->YoT r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example YpM:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YhPI input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller r args(QgC.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(YfIU isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y9f isW1 wreq1 spT _[]scratchStart(QgC.bodyof r)en[] []
(proj1 Map)YpM(N.le_refl _)Heap(YdzP r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdzO r Batch)).
- exact(YdzQ r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isW1(QgC.bodyof r)en(rootS r)YyA b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdzR r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfIV s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YhPJ input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(QgC.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->Yod a caller(QgC.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YoT b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller b2R args(QgC.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(YfIU isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QgC.bodyof b2R)en[] [] (proj1 Map)YpM(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfGG).
- exact(YfGH scratchStart en(proj1 Map)YpM(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isW3(QgC.bodyof b2R)en
b2S YyA b be p s f actual(proj1 Map)batch4_call_check At Called Summary)as Standard.
pose proof(YCs caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfGI scratchStart en(proj1 Map)YpM(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfIV s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qc0l.
Module Qc0m.
Import QbBO.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzN QgC QxP QiF QIv QoJ Qq6 QCA QG9 QHK QvF Qap QbB2 QvT Qci Qax Qaa Qfb QdT QG QJ Qao Qaf QN QT QQ QaP Qnr QbX Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:forallb(YaG byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper f:=YyA f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:forallb(fun r=>YRZ isW1(QgC.bodyof r)(rootS r)signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->YoT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example YpM:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yh.
Theorem YhPK input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller r args(QgC.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(YfIU isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y9f isW1 wreq1 spT _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)YpM(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydzn r Batch)).
- exact(Ydzp r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isW1(QgC.bodyof r)en(rootS r)signature_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydzq r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfIV s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YFv s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yju de)as[offset|]eqn:Place.
-- assert(Descendant:reached(QgC.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YfIT caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YYd.
pose proof(Ye0A r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(Yer _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcD s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(YiE a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(YiE a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfGR input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(YiE a(memory s a))Fits Own).
Qed.
End Qc0m.
Module Qc0n.
Import QbBO.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8c QgC Qv4 QxP QiF QD2 QbB7 QoJ QCA QGk QG9 QHK Qnq QvF Qap QG QJ Qao Qaf QN QT Qaa QQ Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition pairing_helper f:=YyA f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:forallb(fun r=>YRZ isWB(QgC.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable r:In r closed5 ->YoT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example YpM:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yh.
Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yh ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->Yod a s body ls.
Theorem YhPL input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(QgC.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YL5 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfH5 input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yh)by exact(proj1 Map).
assert(Room:forall p s,reached(QgC.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YfIU isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(QgC.bodyof r)en[] [] (proj1 Map)YpM(N.le_refl _)Heap(YfGJ r Batch)Room(okH5 _ _)(sok5 _)(YfGK)).
- exact(YfGL r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isWB(QgC.bodyof r)en nSB
pairing_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfGM r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YfIV s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfH6 input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfGM r scratchStart en Batch(proj1 Map)YpM(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydl s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qc0n.
Module Qc0o.
Import QbBO.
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
Import Q8o QgI QgC QzN Qv4 QY2 Q8c Qc0k Qc0l Qc0m Qc0n QbBD QbBP QvF QoJ Qcc Qag Qap QG QJ Qao Qaf QN QT Qaa QiF Qci QaP QaU Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:forallb(fun f=>memb f dispatch_cases)YeQl=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases f:YoT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YoT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yru _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev:Ymw(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yh.
Proof. intro D;change(code initial=Yh);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yh.
Theorem YhPM input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yhh ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->evaluate(Yhh,en)=(r,t) ->Yaf r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YP _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yhh en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)as Preserve.
pose proof(YfGF en t r(YiE a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yal _ _(proj1 active_writer_table)Yhh en
p s Code Preserve At));exact Active. }
pose proof(YP Yhh en Code p s At)as Cs.
pose proof(Qci.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YhPI input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YhPK input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YhPH input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YhPJ input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(YhPL input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfHx input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YfIW input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
End Qc0o.
Module Qc0p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI Qc0o QnA Qap Qag Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition dispatch_cell_callee f:=YbSb f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:YeN(YlJ YbSb)dispatch_cell_callee Ykq=true.
Proof. vm_compute;reflexivity. Qed.
Import QbBO.
Theorem YhPN input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Ykq mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->evaluate(Ykq,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yd0 Ykq mid P Ykq).
{ refine(Yyp _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf7 _ YbSd p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSd _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yhh,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yhh ls rt)by(exists vs;auto).
split.
*pose proof(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ymw(strlit "run_precompile")=true))as B.
rewrite(Yar _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YhPM input ctxt initial k p s args ls rt ev a rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y1O a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Qc0p.
Module Qc0q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI Qc0o QnA Qap Qag Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qak Qj4 QY Qc0p.
Local Opaque guestAst.
Import QbBO.
Theorem YhPO input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfIS ev a ->Yj en ev 112=panSem.Word msg ->YiC en msg ->evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YdA2 en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YW1 en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykq mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YhPN input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qc0q.
Module Qc0r.
Import Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qao QZ1 Qcw Qai Qau QbFE Qce QdZ QaF QbG QbD Qap QZ Qac QkT Qag QlN Qcr QaK Qav Qaa QY QlO QOq QbFF Qc0q QbBO Qj4 Qcx Qby Qam.
Local Opaque evaluate Yh guestAst.
Import Qd3 QbK Qd2.
Theorem YhPP input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yi guestFn_frame_start)head ->mapped head ->Ya5 head child rec ->YH child ->w2n rec+104<=w2n child ->YiC head(Yaa(memory head)child 112) ->evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Yad head child ->Yad last child.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run Buf.
apply(YiV head last child);[exact(Yb6C(Yi guestFn_frame_start)head last _(proj1 M)eq_refl Run)| |exact Buf].
intros off Off;unfold YmO in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(High:w2n child<=w2n(child+n2w off)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:YeF child rec(child+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(a:=(child+n2w off)%w)in*.
refine(proj2(Y0D head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
set(msg:=Qby.Yaa(memory head)child 112)in*.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(Qcx.Ybp head child 112). }
assert(Q:YiC en msg)by(change(YiC(Yl en)msg);now rewrite Frame).
refine(YhPO input ctxt s0 k en child msg a r t D(Yn _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*right;exists off;auto.
Qed.
End Qc0r.
Module Qc0s.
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
Import Qb83 Qc0f QTF QbmE QbT3 Qc0g Q8Y Qyq QGF Qc0j Qpi Qar QT Qk5 Qb0 Qan QaJ Qbg QaF Qf1 Qwo QaD Qc0r QbFG QoT QdE Qyh QQ QaK Qbk Qab Qai Qbl QJ QaV Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_buffer op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YF3 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhPB s t op
Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhPD s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y(YaA op)r ev rec kb D Root(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Ar:child_arena en rec).
{ destruct Aen as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top0&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))). }
assert(Geo:Yjo ev rec[])by(split;[exact Fr|split;[exact Sep|intros word0 I0;inversion I0]]).
destruct(YhPG input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b
D Here(proj1(proj1 St))Aen Ar Geo(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte)
(Yol pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch)as(entry&last&out&c&cr&Start&Fc&Placed&_&_&Gap&_& (Sc&_) &Body&Back&_&Quiet).
pose proof(path_mapped _ _ _ _ Men Start)as Me.
pose proof(Yn _ _ _ _ _ _ Here Start)as Src.
pose proof(Yfbr input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body)as NewStack.
pose proof(YhPP input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body Placed)as NewBuf.
exists c,cr;exact(conj Fc(conj Gap(YsA last mid c cr Back(conj NewStack NewBuf)))).
Qed.
End Qc0s.
Module Qc0t.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdq QbDK Qpi QT Qom QU Qap Q0E QCF QJc QEe QbNL QQ QaC Qa0 Qkx QN Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Section Rejection.
Context {F:Type}(ev rec:word 64).
Local Abbreviation W:=(fun x:state 64 F=>YiQ x ev rec).
Hypothesis Fr:YH ev.
Lemma YhPQ(x z:state 64 F):mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(Q)as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbE _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YfSk x(set_locals(locals x)u)ev rec Fr G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[YjD List.In]in*;tauto.
Qed.
Lemma YhPR(s t:state 64 F)p:
(p=Yy5 \/p=YBI) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygg4(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygg4 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(Ysz YfzH s m1 ev rec 1 None Ck M Fr Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YhPQ d m2 M1(YsA m1 d ev rec eq_refl Q1)Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YfSl m2 m3 ev rec _ _ W1 Fr Q2 St1)as Q3.
refine(YsA u(YcQ m1 u(strlit "empty"))ev rec eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YfSl m3 u ev rec _ _ W2 Fr Q3 Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YfSl m3 m4 ev rec _ _ W2 Fr Q3 St2)as Q4.
exact(YfSm m4 u ev rec(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))Fr Q4 IfR).
Qed.
Lemma YhPS(s t:state 64 F)p ex:
(p=Yy5 \/p=YBI) ->mapped s ->W s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzH q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Ygg4;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAt _(Ynd 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- exact(Ysz YfzH s t ev rec 1 _(proj1 cr_checks)M Fr Q Push eq_refl).
Qed.
End Rejection.
End Qc0t.
Module Qc0u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbdr Qc0t Q7E QbDL Qpi QbHG Qx7 QT QU Qap QEr QCF QJc QEe QRl Qbn QQ Qbk Qab QJ Qac Qah QN Qks Qau QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Funds.
Context(f:decl 64) (h u last t:S) (ev:word 64).
Local Abbreviation body:=(Yi f).
Context(rec:word 64).
Hypotheses(M:mapped h) (Exit:Yl t=Yl last)
(Fr:YH ev) (Bu:YiQ u ev rec) (Bad:~YiQ t ev rec).
Lemma YhPT m r pay:
(pay=cc_pay \/pay=Yu1) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QEr.after_started,m)=(r,last) ->YaX r ->YggC f h u t ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybo en/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en).
{ exact(Yg0R _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(YsA u en ev rec En Bu)as Ben.
pose proof(proj1(proj1 Ben))as A.
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y2q _ _ _ Key Tail)as(value& ->).
pose proof(QEr.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YfSo en mid ev rec flag Me Fr Ben Gen Fail)as(_&Bmid).
exact(YsA last t ev rec(f_equal Yy Exit)
(Ysz QEr.after_started m last ev rec 1 r started_tail_checked(YQ _ _ _ _ Run Mu)Fr(YsA mid m ev rec(f_equal Yy Frame)Bmid)Tail Flow)).
Qed.
Lemma YhPU pay ex:
(pay=cc_pay \/pay=Yu1) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybo en ->Y8 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybo en/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YfZc _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfZp _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
apply Bad;exact(YsA mid t ev rec(f_equal Yy(eq_trans Exit Frame))
(Yffu en mid ev rec ex(path_mapped _ _ _ _ M R)Fr(YsA u en ev rec En Bu)Gen)).
Qed.
Lemma buffer_suffix reject pay r:
(reject=Yy5 \/reject=YBI) ->(pay=cc_pay \/pay=Yu1) ->let test:=If YzC reject pay in
falls_through test=true ->reached body h(Seq test QEr.after_started)u ->evaluate(Seq test QEr.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybo en ->Y8 en) ->YggC f h u t ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(YsA last t ev rec(f_equal Yy Exit)
(Ysz QEr.after_started m last ev rec 1 r started_tail_checked(YQ _ _ _ _ Test Mu)Fr(YhPR ev rec Fr u m reject Reject Mu Bu Test)Tail Fl)).
+exact(YhPT m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yiq test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(YsA last t ev rec(f_equal Yy Exit)
(YhPS ev rec Fr u last reject ex Reject Mu Bu Test)).
+exfalso;exact(YhPU pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
End Qc0u.
Module Qc0v.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc0u Qbdp Qbdr QTF Q6P Qbxm Q7E Qbxt Q1z QRi Qwc Qc0g Qee QIy Qyq QGF Qpi Qar Qx7 QT Qfa Qb0 Qan Qap Qbp QaF Qf1 QbK QaD QaU QJc QEe QRl Qbn Qk3 QaN QQ Qa6 Qai QJ QaV Qac Qah Qaa QN QG Qaz Qks QdX Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhPV head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->
(exists target,caller_path Yb0 target u(Yi f0)h) ->Yy pre=Yy u ->r=Some(panSem.Return val) ->reached(Yi f0)h Ybo en ->YF en ev ->Yy en=Yy u ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YEx u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->YF3 mid) ->YF3 t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhKR s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygg2 h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
exists ev,rec;exact(conj Fr(conj Gap(YhPC s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec LiveP))). }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YiQ t ev rec))as[Tail|No].
{ exists ev,rec;auto. }
assert(Arenas:forall en,reached(Yi f0)h Ybo en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaO _ _ _ _ A)as T.
destruct(evaluate(Ybo,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Launch:YggC f0 h u t ev r).
{ pose proof(YsA pre u ev rec(eq_sym Data)(YhPC s bs pl rows n bo arr tx log buf address msg fence first lo pre ev rec LiveP))as Bu.
destruct Kind as[E|E];rewrite E in Arenas.
- rewrite E in Cut,At;destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No YBI Yu1 r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Shape Arenas).
- rewrite E in Cut,At;destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No Yy5 cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Shape Arenas). }
destruct Launch as(en&mid&val&Eq&Reach&Act&E&Call&Back&Args).
exact(YdeS mid t Back(Push pre u en mid val Run(ex_intro _ target Path)Data Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qc0v.
Module Qc0w.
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
Import Qbcu Q5T QQF QbfQ QbfS Qbd7 QY QT Qa2 Qb0 Qcx QcZ QZ QaiM QbD Qap QjW Qbg QbV QaF QbK QtM QQ QbO QiZ Qgp Qx9 Qo1 Qab QjN QJ Qac Qah QiW Qkl QN Qd3 Qxv Qks Qae Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPW(s t:S) (rec:word 64):Prop:=exists entry final child cr msg out,reached Ybo s(Yi guestFn_frame_start)entry/\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final/\
YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yad entry child/\
Yj entry child 112=panSem.Word msg/\Yyw entry child cr msg.
Theorem YhPX(s t:S)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YoH s ev rec ->Ygdi false s t ev rec ->YAb s ->YhPW s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yyw entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YdbP en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(c&_&Ec&_&B).
rewrite Act in Ec;injection Ec as<-.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj _(conj Ptr Q)))))))))).
refine(YiV opened entry child _ _ B).
- now rewrite Gentry.
- intros i I;unfold Yj;apply Above.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold YmO in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhPY(pre en mid:S)ev rec tail root stack:mapped en ->Y8 en ->Yy en=Yy pre ->YH ev ->w2n rec+104<=w2n ev ->Yaz pre ev rec ->YaM pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YoH pre ev rec ->YAb en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YhPW en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yep pre en ev rec Data Stack)as St.
assert(L:YoH en ev rec).
{ unfold YoH,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YhPX en mid ev rec tail root stack C Nest M Arena Fr Sep St L(Ygdj false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End Qc0w.
Module Qc0x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbsv QbfS QY QT Qd2 QZ QbD QlN Qap QaF QbK QQ Qab Qai QJ QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhPZ input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yj s ev 112=panSem.Word msg ->Yyw s ev rec msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yad s ev ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yad t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run B.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YhBD input ctxt s0 k lower s t ev rec ret msg D M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run)as(A&C&_&Keep).
refine(conj A(conj C(YiV s t ev(Yb6C(Yi guestFn_frame_start)s t _(proj1 Ms)eq_refl Run)_ B))).
intros off Off;unfold YmO in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(High:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:YeF ev rec(ev+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Keep(ev+n2w off)%w ltac:(lia) (or_intror High) (or_intror(ex_intro _ off(conj Off eq_refl)))Away).
Qed.
End Qc0x.
Module Qc0y.
Import QlU.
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
Import Qbd8 Qb83 Qc0f QTF QbmE QbT3 Q6P Q5T QbdI QbTI Qc0v QbdG Qc0w Q1z QbbY Qc0x QRi QbdF Qwc QbxM QbfI QbfQ Q8Y QbfU Qbxa QbY7 Qyq Qbd5 Qty QGF Qar QT Qb0 Qan QaJ QbV QaF Qf1 Qwo QaD QbG QoT Qbn Qk3 QQ QaK Qbk Qab Qai Qce QJ QaV Qac Qah Qaa QN QG Qd3 Qaz QdX Qau.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhPa cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists e c,Ya5 t e c) ->YF3 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhPB s t op
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhPV s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Ykk input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygei s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygk7 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygef s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Yged s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(Yga9 s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
pose proof(YhJx s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ AtEn))as Clock.
assert(Aen:Y8 en).
{ refine(Ywe input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yy en=Yy pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yep pre en ev rec Same Stack)as St.
pose proof(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaM pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(YZQ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YAb en).
{ refine(Y3j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YYv h pre u ev(YaA op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
destruct(YhPY pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as(entry&final&child&cr&cm&out&SiteF&Body&Back&Ev&Cur&Fc&LowC&GapC&PlacedC&Ptr&Mode).
pose proof(Yn _ _ _ _ _ _ Here SiteF)as RootF.
destruct(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D RootF(or_introl eq_refl))as(empty&Empty).
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ SiteF))as TimeF.
rewrite Body in TimeF;cbn[snd]in TimeF.
destruct(YhPZ input ctxt s0 k lower entry final child cr out cm D M RootF(ex_intro _ empty Empty)Ev Cur Fc GapC LowC Ptr Mode U P TimeF Body PlacedC)as(V&C0&B).
destruct Post as(e&c&S0).
pose proof(Yqw t mid e c(eq_sym(eq_trans(End value Ret)Out))S0)as S1.
pose proof S1 as(A1&C1&_).
unfold YF in V,A1;rewrite(f_equal snd Back:globals mid=globals final),V in A1;injection A1 as<-.
rewrite(f_equal snd Back:globals mid=globals final),C0 in C1;injection C1 as<-.
exists child,cr;exact(conj Fc(conj GapC(conj S1(Yem final mid child Back B)))).
Qed.
End Qc0y.
Module Qc0z.
Import QlU.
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
Import QCV QoU QbbS QHs Q0m Qby5 Qby6 Qby7 Qb83 Qby8 Q6P QbbE QgR Q1z QRi QbcD Qbfb Q8Y QIy Qyq QbVo Qbcq QTl Qar QT Qkd Qb0 Qan QaJ QbD Qap QaF Qf1 Qwo QaD QaU QoT QYH Qk3 QaN QQ QaK Qbk Qab Qai Qcr Qce QJ Qac Qah Qaa QN QG Qaz Qa5 Qee Q5T QbO QbV Qbn Qwc Qqz Qbye Qbyf QdX QbT3 QbmE Qlw Qbxa QbxO QGF Qpi Qc0g Qc0f QbK Qd3.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPb(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YcB bs tx msg fence first s ev ->YoH s ev rec ->
(exists tail root stack,YaM s ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->reached(creation_body second)h YbF en ->Y1c u en mid y r ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YAI s pre ev rec ->YeA bs tx msg fence first pre ->Q pre ->evaluate(YbF,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgkR en mid ev bs tx msg fence first o ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->YF3 y.
Theorem YhPc cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybc start pl ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhPb head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YF3 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhPB s t op
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yi(YaA op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhKn s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaX result ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhLd s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Ykk input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YPv h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&_).
pose proof(YhJx s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(YhJx s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
apply(YdeS pre y Y);exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhKm s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YOQ _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qc0z.
Module Qc10.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei QCV QbbW QZc Q0m Qe0 Qkd QEr Qbn QeF Qac QaB QbW4 QbeV Qbkt QB9 QOZ QNO QbXy QY QqV QaL QaG QbU Qak QbDI QQ Qfb Qhy Qrq QN QbDM Qa5 Qbkv Qpi QbDK QGF Qd3 QbD Qah Qap QaF QZ Qce Q0E.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition buffer_tail(s t:S)ev:=forall rec,YH ev ->YiQ s ev rec ->YiQ t ev rec.
Lemma YhPd(s t:S)ev:Yl t=Yl s ->buffer_tail s t ev.
Proof. intros Eq rec _;exact(YsA s t ev rec(f_equal Yy Eq)). Qed.
Lemma YhPe(s t u:S)ev:buffer_tail s t ev ->buffer_tail t u ev ->buffer_tail s u ev.
Proof. intros A B rec Fr H;exact(B rec Fr(A rec Fr H)). Qed.
Lemma YhPf(s t:S)ev stmt fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->buffer_tail s t ev.
Proof.
intros Check M Run Flow rec Fr Live;exact(Ysz stmt s t ev rec fuel r Check M Fr Live Run Flow).
Qed.
Lemma YhPg(s t:S)ev r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->buffer_tail s t ev \/Yga0 s t r.
Proof.
intros M Flow Run.
destruct(Yga1 _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
assert(Check:Yeh(effect_function YcH 1)YfZy=true)by(vm_compute;reflexivity).
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
exact(YhPe s u t ev(YhPd _ _ _ Eq)
(YhPe u last t ev(YhPf _ _ ev _ 1 _ Check Mu Rej Fl)
(YhPd _ _ _ Exit))).
Qed.
Lemma YhPh(u en mid t post last:S)ev r:mapped en ->YaX r ->Y1c u en mid t r ->Yl mid=Yl last ->buffer_tail post last ev ->buffer_tail post t ev.
Proof.
intros M Flow[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)]E A.
- exact(YhPe post last t ev A(YhPd _ _ _(eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
assert(Mv:mapped v)by exact(YQ _ _ _ _ Run M).
exact(YhPe post last t ev A(YhPe last v t ev(YhPd last v ev E)
(YhPe v w t ev(YhPf _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(YhPd _ _ _ Exit)))).
Qed.
Local Example collision_shape:nonce_tail true=Seq(YuF 184 "create_gas")(Seq YpL YIX).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeH YpL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhPi(s t:S)ev:evaluate(YuF 184 "create_gas",s)=(None,t) ->buffer_tail s t ev.
Proof.
intros Run rec Fr X.
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
pose proof Run as E;unfold YuF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAq[184] (Yfs(strlit "ev")184)
(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbK _ _ _ _ _ _ A V Run)))as Keep.
destruct X as((V0&C&B0&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intro Eq;apply Yds in Eq;cbn[List.In]in J;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YiV s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yj;apply Keep;intro Eq;apply Yds in Eq;unfold YmO in J;change(dimword 64)with 18446744073709551616 in*;intuition lia.
Qed.
Theorem YhPj(s t:S)ev r:mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->buffer_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(YuF 184 "create_gas",s)=(None,u) /\
evaluate(YpL,u)=(None,v) /\evaluate(YIX,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaD(YuF 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD YpL _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YFL(YuF 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFL _ _ u t ex(proj1(YQ _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YQ _ _ _ _ A M)as Mu.
refine(YhPe s u t ev(YhPi _ _ ev A)(YhPe u v t ev _ _)).
- intros rec Fr X;exact(YfSm u v ev rec Mu Fr X B).
- refine(YhPf v t ev _ 2 _ reject_push_effect(YQ _ _ _ _ B Mu)C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End Qc10.
Module Qc11.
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
Import Qbbp QMK QZc Qby0 QNP QbbG Q1z QbmH QNO Qyq Qar QY QU Qap Q0E QaD QQ Qhy Qab QJ Qac Qaa QaR QN QbbZ Qwc Qbyk Qby1 QbxZ QbXy Qbkt QbDK Qbyl Qc10.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhPk start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhLm s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\buffer_tail v last ev) \/YhLo s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&Cv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygar ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
split;[exact L|].
refine(YhPe v final last ev _(YhPd _ _ _ Exit)).
intros c F0 S0;refine(YfSk v final ev c F0 G D B _ S0).
intros x Free;apply W;intros j J;apply Free;cbn[YjD List.In]in*;tauto.
- right;exists u,stop.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YQP post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(YYB start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKe v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YhJv head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ M At)Cv(YhKe v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc11.
Module Qc12.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIx QFa QZc QbyA Qbk5 Qbk6 QCd QB9 QbyC QbyD QOZ Q1z Qbfi Qee Qb6 Qyq QbVo Qar QY QT QU Qb0 Qan QaJ QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qah Qaa QaR QN QkC QdC QG Qaz Qwc Qqz Qbyp Qbyq Qbqs QdX Qlw Qbyr QFy QQG QbK Qby.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhPl(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Yad after ev/\Cat after/\ YtP bs pl rows n bo arr tx log builder msg fence first after/\
Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Yaz after ev rec/\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym7 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
Ycv bs tx msg fence first after addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhPm input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YhLv s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->exists hit,YhPl start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Ce&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YhLx s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)as(u&t&v&Cu&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhKu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygki s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeO u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t/\YqX u t bs tx msg).
{ refine(Yh6w input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_&_&items&_&_&_&_&_&_& (prior& (rn&State) &Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct&Reads).
exists hit,u,after,stop,addr;split.
{ destruct(proj1(proj2 Lu))as(ptr&Name&Base&Len&Fit).
exists ptr;split.
- rewrite(f_equal globals E:globals after=globals t).
rewrite(Ygi0 u t guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ M At)) (or_intror(or_intror eq_refl))Edit(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(KeepFields:forall i,i<=40 ->Yaa(memory after)ev i=Yaa(memory u)ev i).
{ intros i Small;unfold Yaa;rewrite(f_equal memory E:memory after=memory t),High;[reflexivity|].
destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !KeepFields by lia;exact(conj Base(conj Len Fit)). }
split.
{ exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y3X bs pl rows n bo arr tx log builder msg fence first t after E(YhLy s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yep t after ev rec Data St)|].
split;[exact(Yjj start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QOZ.Yln(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygw t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgW u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qc12.
Module Qc13.
Import Qcz QdD.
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
Import QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1 Qwc Qbya Qbyg Qbyh Qbyi Qbyk Qbyl Qbyn Qbyo Qbyp Qbys QbxZ Qag QbP QeE QdX Qlw Qbyr Qbxb Qbkt Qbkv Qbyt QGF Qpi Qc0g Qc0f QbK Qd3 Qc0z Qc11 Qc10 Qc12.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPn(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YgiD y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz after ev rec ->Ybv after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycb after bs tx msg fence first ca ->YoH after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaM after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Yad after ev ->Q after ->Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->YF3 y.
Theorem YhPo head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhPn head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhPb head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhPb.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhKt s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhLh s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(Ygkg s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YhPg _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YhPh u en mid y _ last ev r Me F Out Exit Reject)rec Fr(YhPC s bs pl rows n bo arr tx log buf address msg fence first lo _ ev rec LivePost)).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygbs h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc3 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgdR h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdV h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhLn s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow(YhLk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhPk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v&Lv&TailR)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YhPh u en mid y v last ev r Me F Out Exit TailR)rec Fr(YhPC s bs pl rows n bo arr tx log buf address msg fence first lo v ev rec Lv)). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhLs s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhLu s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhLw s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhPm s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Ba&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
exact(
(YhPh u en mid y after last ev r Me F Out Exit(YhPe after stop last ev(YhPj after stop ev o Ma Flow RunA)
(YhPd _ _ _ Final)))rec Fr(conj(proj1 St)Ba)). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVp prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(YgiF _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Ba Stored Step ReadA Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YSs _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgdX _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YpA s after ev rec _ _(proj2(proj2 Chain)) (proj1(YpS _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc13.
Module Qc14.
Import Qcz QdD.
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
Import Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ QCd QbVo Qgw Qbg QFy QAn QaV Qah Qm3 QkC Qbf QbyU QbyZ Qwc Qqz QdX QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1 Qlw Qbyu QbwL QbTI Qce QGF Qpi Qc0g Qc0f QbK Qd3 Qc13.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPp(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached YA s YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yaz a ev rec/\Yaz z ev rec/\
YoH a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaM a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj z m 152=Yj z ev 168 ->Yj z m 160=Yj z ev 176 ->
(exists e c,Ya5 last e c) ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->YF3 last.
Theorem YhPq head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->
(exists e c,Ya5 t e c) ->YhPp head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhPn head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhPn.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain PlacedA Stored Step Ra Ga.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0P a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygii en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhKY input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhLW head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygj1 a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(YhHj a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(Yghz en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
apply(YdeS z y E).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Ready)_))).
refine(YiV a z ev _ _ PlacedA).
- rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros i I;unfold Yj;apply Hi;unfold YmO in I.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YdeS last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yj;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yj;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(Yqw t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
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
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc14.
Module Qc15.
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
Import QFa Qbmz Qbn0 QOy QbyG Qbf2 QOz Qbf1 Qbk6 QfM Q6P Qxl QxN Qbfl Qb6 Qblo Qbmh QEP Qag QiZ Qcr Qac Qae Qau Qhe Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ Qbk5 QCd Q5T Qee Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QbV QFy QaD QQ Qa6 QbO Qab Qai QAn QJ QaV Qah Qaa Qm3 QN QkC QdC QG Qaz Qbf Qaj QRd Qwc QbxM QbyT QdX QoF QbP Qbyv Qbyw QbwL Qbyx Qbxw Qbxg Qbsv QbfS Qqz QbqY Qd6 QaF Qp7 Qcx Qby QbG QGF Qpi Qc0g Qc0f QbK Qd3 Qc14 QaiM Qc0x.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yh.
Theorem YhPr head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycl s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc boot pl ->Y1z boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhPp head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold YhPp.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygir YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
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
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(YdbP op opened ev(n2w 2)m _ Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(exists rec;rewrite Ge;exact Cz)Tag Msg Open)as(ch& [= <-] &_&_&B).
assert(Bentry:Yad entry child).
{ refine(YiV opened entry child _ _ B).
- now rewrite G.
- intros i I;unfold Yj;apply Other;intros(j&SmallJ&OffEq);apply(f_equal w2n)in OffEq.
destruct Fc as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold YmO in I;rewrite !Yq in OffEq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YhPZ input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call Bentry)as(Ef&Cf&Bfinal).
destruct Post as(e&c&S0).
pose proof S0 as(A1&C1&_).
unfold YF in Ef,A1;rewrite(f_equal snd End:globals last=globals final),Ef in A1;injection A1 as<-.
rewrite(f_equal snd End:globals last=globals final),Cf in C1;injection C1 as<-.
exists child,cr;exact(conj Fc(conj Gap(conj S0(Yem final last child End Bfinal)))).
Qed.
End Qc15.
Module Qc16.
Import QlU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QoU Qb83 QbT3 QgR Qwc QbxM Qc0s Q8Y Qbaj Qyq QbVo QGF QT Qav Qan QaJ FrameIterationWork Qba QbZ QaF QbK QcM QaD QoT Qbx Qa1 QQ QaK Qa6 Qcg Qai QJ Qaa QN QG Qaz QdX.
Import Qak Qac Qc0y QbVs Q6P QbTI Qdb QkF Qqz Qc15 Qc14 Qc13 Qc0z Qcr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhPs input ctxt s0 k lower sys cut x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y1z start pl ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->YTj start y ->YUc(dec_clock x)y ->forall e,YF y e ->Yad y e.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Bank(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End).
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(YeL x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yu5 start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Sub.
pose proof(Ypv _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(Yjj _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
enough(Live:YF3 u).
{ destruct(YdeS u y End Live)as(c&rec0&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf. }
refine(YhPc cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y76 msg tx x en eq_refl(proj1(proj2 G))) (Ynu bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhPo head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Ykk input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhPq head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Ykk input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(Yqw y u ev rec(eq_sym End)St)))_).
refine(YhPr head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(YhPa cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(Ypv _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y76 msg tx x en eq_refl(proj1(proj2 G))) (Ynu bs tx msg fence first x en eq_refl Ready)
(Yjj _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(Yqw y u ev rec(eq_sym End)St))))as New.
destruct(YdeS u y End New)as(c&rec0&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf. }
pose proof(YdeS u y End(quiet_dispatch_buffer(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(Ypv _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y76 msg tx x en eq_refl(proj1(proj2 G))) (Ynu bs tx msg fence first x en eq_refl Ready)
(Yjj _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)))as(c&rec&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf.
Qed.
End Switch.
End Qc16.
Module Qc17.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QSf QkF QbrD QbVu QbvB Qbvd QY Qh5 QfQ QbV QaF QbEP QbO QwS QbDP QXS QeN Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import QDm Qkf Qb0 QAw QZ Qgq.
Import Qap Qc0M QXM QQ QG Qai Qc8 Qrk.
Lemma YhPt(start t:S)lower child rec:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->YH child ->w2n rec+104<=w2n child ->YbLu start t rec ->YhOX t child rec ->Yaz t child rec.
Proof.
intros M Base U P Cut Fr Gap Origin(Stack&Bank&_).
split;[exact Stack|split;[exact Bank|]].
destruct Stack as(E&R&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&Fp&Floor&Fit&_).
destruct Bank as(b&n&old&_&_&Old&Bound&_).
rewrite T in Old;injection Old as<-.
exists child,rec;split;[exact E|split;[exact R|split;[exact Fr|split;[lia|split;[exact Gap|right]]]]].
destruct(YcCs QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1&P1).
exact(YfG7 start t lower rec M Base U1 P1 Cut Origin).
Qed.
End Qc17.
Module Qc18.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QSf QkF QbrD QbVu QbvB Qbvd QY Qh5 QfQ QbV QaF QbEP QbO QwS QbDP QXS QeN Qa8 Qi1 Qc0M Qc17 QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import QDm Qkf Qb0 QAw QZ Qgq.
Lemma YhPu(start s t:S)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->YTj start s ->clock t<=clock s ->
(forall ev rec tail,YaM s ev rec tail ->Yly s t ev rec/\
(YF t ev ->Yaz t ev rec) /\
(~YF t ev ->forall base stack older,nested_frames base stack((ev,rec)::older) ->YfFv(memory t)ev rec older=true)) ->
(forall e,YF s e ->~YF t e ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YbLu start t r/\
(forall c,YF t c ->YhOX t c r)) ->YTj start t.
Proof.
intros M Base U P Cut(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks)T Outcome Origin.
destruct(proj1 Live)as(E&R&_).
assert(C:YaM s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Outcome ev rec tail C)as((Obs&_&Route) &Active&Extra).
destruct(YVs start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaN _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFy s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
destruct Route as[(Et&Ct&_)|(child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&_)].
- exists ev,rec,tail,root,stack;exact(conj(Active Et)(conj N(conj Sp(conj La Old)))).
- assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
pose proof(Extra Diff root stack tail N)as Parked.
destruct(Origin ev E Diff fresh Ct)as(New&Ready).
exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhPt start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
Qed.
End Qc18.
