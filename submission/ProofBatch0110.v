From Candidate Require Import ProofBatch0063 ProofBatch0081 ProofBatch0106 ProofBatch0095 ProofBatch0078 ProofBatch0080 ProofBatch0109 ProofBatch0100 ProofBatch0097 ProofBatch0090 ProofBatch0006 ProofBatch0035 ProofBatch0026 ProofBatch0002 ProofBatch0018 ProofBatch0014 ProofBatch0023 ProofBatch0054 ProofBatch0000 ProofBatch0084 ProofBatch0039 ProofBatch0077 ProofBatch0057 ProofBatch0003 ProofBatch0010 ProofBatch0067 ProofBatch0092 ProofBatch0021 ProofBatch0007 ProofBatch0022 ProofBatch0043 ProofBatch0066 ProofBatch0004 ProofBatch0076 ProofBatch0040 ProofBatch0034 ProofBatch0019 ProofBatch0108 ProofBatch0073 ProofBatch0091 ProofBatch0082 ProofBatch0055 ProofBatch0047 ProofBatch0086 ProofBatch0036 ProofBatch0011 ProofBatch0037 ProofBatch0046 ProofBatch0098 ProofBatch0101 ProofBatch0103 ProofBatch0058 ProofBatch0056 ProofBatch0062 ProofBatch0009 ProofBatch0083 ProofBatch0024 ProofBatch0012 ProofBatch0045 ProofBatch0032 ProofBatch0013 ProofBatch0089 ProofBatch0085 ProofBatch0093 ProofBatch0071 ProofBatch0072 ProofBatch0025 ProofBatch0044 ProofBatch0075 ProofBatch0102 ProofBatch0096 ProofBatch0069 ProofBatch0094 ProofBatch0088 ProofBatch0001 ProofBatch0005 ProofBatch0099 ProofBatch0107 ProofBatch0064 ProofBatch0070 ProofBatch0049 ProofBatch0059 ProofBatch0028 ProofBatch0105 ProofBatch0104.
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
Import QtN QYz QbsC QzT Qui Qbgb QXd QZ Qcu Qaa FrameIterationWork Qa4 QaR QQ QC0 QAt Qcn Qab QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbzf Qbgc Q9e QSA Qag QBK Qvi QaG Qao Qa3 Qbu.
Lemma YhKd(start x en z:S)child rec parent prev kind message rest rv bs pl rows n bo arr tx log buf msg fence first:Yvm start x ->YsA x en child rec parent prev kind message rest ->YkQ x en ->YDD bs pl rows n bo arr tx log buf msg fence first en ->Yl3 en parent prev ->mapped en ->evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) ->YF z parent ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->w2n(Y8(memory x)rec 48)<=w2n prev ->YYV en z parent ->Ya7 z parent prev/\Yvi z parent prev/\ exists l,YDP z parent prev l/\Yl z parent 88=panSem.Word l.
Proof.
intros(_&All) (Chain&Link&NZ&Fc&Lo&Gap&Above&Fr&Room&Act&Cur&EnLink) (High&Keys&_) (_&e&q&p&r&tag&m& (Ev&R& (ew&Empty) &_) &L&_& (base&old&cap&B&_&C&_&Limit&Bottom&End) &_) (_&Apart)M Run A Rc Mark(Keep&sp&cap' &H&Cp&Size).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
destruct L as(Eq&_);rewrite(proj1 EnLink)in Eq;injection Eq as<-.
rewrite Keep,C in Cp by auto;injection Cp as<-.
destruct(All child rec _ Chain)as((l0& ((_&_&a&b&E&D&_&_&_&Tag) &_) ) & (l&Place&Slot) &_).
unfold YF in E;rewrite(proj1 Chain)in E;injection E as<-;rewrite(proj1(proj2 Chain))in D;injection D as<-.
destruct Tag as[Bad|Valid];[rewrite(proj1(proj2(proj2 Link)))in Bad;injection Bad as Eq;contradiction|].
destruct(Ydyd _ _ Valid)as(_&_&Low&Ordered&_).
destruct(Yg8E en z rec rv(proj1 M)Cur Run)as(Fp&Top).
assert(Word:forall i,i<=56 ->Y8(memory en)rec i=Y8(memory x)rec i).
{ intros i Sm;unfold Y8;rewrite High;[reflexivity|].
change(w2n Yy)with scratchStart;rewrite Yo by(pose proof(w2n_lt child);lia);lia. }
rewrite Word in Fp,Top by lia.
assert(Bz:Yl z parent 8=panSem.Word base)by(rewrite Keep by auto;exact B).
assert(Cz:Yl z parent 232=panSem.Word cap)by(rewrite Keep by auto;exact C).
split.
- split;[exact A|split;[exact Rc|split]].
+exists ew;rewrite(Yap _ _ empty_key_call_graph(Qcu.finish_body,en)(proj1 M)eq_refl _ _ Run);exact Empty.
+exists base,sp,cap,(Y8(memory x)rec 56),(Y8(memory x)rec 48).
refine(conj Bz(conj H(conj Cz(conj Size(conj Limit(conj Bottom(conj End(conj Top(conj Fp(conj Low(conj Ordered _)))))))))));lia.
- split.
+exists base,cap,(Y8(memory x)rec 48);exact(conj Bz(conj Cz(conj Top(conj Mark(Apart base cap B C))))).
+assert(Q:forall i,i=8 \/i=88 \/i=232 ->Yl z parent i=Yl x parent i).
{ intros i I;rewrite Keep by exact I;unfold Yl;apply High;change(w2n Yy)with scratchStart.
pose proof(proj1 Fr);pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split;[intros b c;rewrite !Q by auto;apply Place|rewrite Q by auto;exact Slot].
Qed.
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
Import QOz Qbgb QXd Qcu Qaa QfB QaG QQ Qbz QC0 Qma Qni QN Qat Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKe(s t:S)p:Prop:=forall b len,YeO s p b len ->forall a,YC b len a ->memory t a=memory s a.
Lemma YhKf(start x en z:S)child rec parent prev rest kind message bs tx msg fence first rv:Yvm start x ->YsA x en child rec parent prev kind message rest ->mapped en ->evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) ->YJv en z parent prev bs tx msg fence first ->YyU en((parent,prev)::rest) -> (forall p r,List.In(p,r)rest ->YhKe en z p) ->YyU z rest.
Proof.
intros((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &_) ((E&R&Chain) &_)M Run Exit Packets Keep.
unfold YF in Ec,E;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
pose proof(Packets parent prev(or_introl eq_refl))as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yf8Z en z root stack0 parent prev rest hp NP(fun p r I=>Packets p r(or_intror I))H(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YNV Qcu.finish_body en z low _(proj1 M)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros a Above;apply(proj1(proj2(proj2 Exit))).
split;[now right|];intro Eq;subst a.
destruct(YaL _ _ _ NP)as((_&Gap&_) &_).
rewrite Yo in Above by(pose proof(w2n_lt parent);lia);lia.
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
Import Parameters.
Import SourceSemantics.
Import QtN QYz QbsC QbY1 QnK QzT Qbgc Qui Qbze Qbzf Qbzh Q9e QXd QcI QZ Qgj Qcu QfK QlE Qcp FrameIterationWork Qa4 QfB QaE QaR QQ Qcn QJ Qab Q4y QN Qa3.
Import Qbvp Qbvo Qbzi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhKg(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->Ywj start x bs tx msg fence first ->Ysx x ->Yh6e head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkQ x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Yl3 en p r/\YDD bs pl rows n bo arr tx log buf msg fence first en/\ (exists rv,result=panSem.Return rv) /\YYV en z p/\YcF z p r/\ YyU en((p,r)::tail) /\(forall q pr,List.In(q,pr)tail ->YhKe en z q)) ->YhKZ x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Ord Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Ypz x mid en(Ynr x mid Eq) (Ypz mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0F start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
2:{ destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_intror(ex_intro _ exn eq_refl)))as(_&_& (rv&Bad) &_);discriminate Bad. }
pose proof(Credit mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Exit&_).
destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Room&Entry&_&Slots&PacketZ&AllEn&Keep).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1&R1&Sp).
pose proof Current as(C2&R2&Sp2).
rewrite C1 in C2;injection C2 as<-;rewrite R1 in R2;injection R2 as<-.
pose proof(Ymx _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as<- <- <-.
assert(Older:YyU y tail).
{ change(YyU(Yj y)tail);rewrite End,Back.
exact(YhKf start x en z child rec p r tail kind m bs tx msg fence first rv(proj1 Full)Parent Me Call Exit AllEn Keep). }
assert(Packet:YcF y p r).
{ change(YcF(Yj y)p r);rewrite End,Back;exact PacketZ. }
pose proof(YhE3 x rec p r kind m(proj2(Ord child rec _ Current)child rec(or_introl eq_refl)) (proj1(proj2 Parent))(proj1(proj2(proj2 Parent))))as Mark.
pose proof(YhKd start x en z child rec p r kind m tail rv bs pl rows n bo arr tx log buf msg fence first(proj1 Full)Parent Protection Entry Room Me Call(proj1 Exit) (proj1(proj2 Exit))Mark Slots)as Shape.
assert(Post:Ya7 y p r/\Yvi y p r/\exists l,YDP y p r l/\Yl y p 88=panSem.Word l).
{ change(Ya7(Yj y)p r/\Yvi(Yj y)p r/\ exists l,YDP(Yj y)p r l/\Yl(Yj y)p 88=panSem.Word l).
rewrite End,Back;exact Shape. }
destruct Post as(St&Ex&L).
exact(conj St(conj Ex(conj Packet(conj Older L)))).
Qed.
End Cleanup.
End Qbzj.
Module Qbzk.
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
Import QbOY QbbV Q97 QbbU Qas Qa2 QU Qmo QDN Qvx QbQw QmN Qao QfB QqO QaE Qng QUD QeG QQ QX4 Qcy QeC Qbi QN Qat Qau QbAC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhKh {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yav(YcH x parent)r) ->packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YDZ s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya9 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Theorem YhKi {F}(x s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo p:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yew s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcF s parent previous ->YJ8 s parent bs pl rows n bo arr tx log builder msg fence first ->Yvl s parent fence ->w2n log+YP<=w2n tx ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->evaluate(Ydm,s)=(None,t) ->packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Current Older E.
destruct(YMQ s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Current)as(L0&R0&A0).
destruct(YMQ x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Older)as(L1&R1&A1).
destruct(YfzT s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 L1 R0 R1)as(L&Rows&Sub).
assert(RowAway:forall r,List.In r L ->Yav(YcH s parent)r)by(intros r I;exact(A0 r(proj1(Sub r I)))).
destruct(YB4 s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(hp&old&fresh&warm&Lay&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgW9 s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf6V s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbN k _(YbK k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yav(YcH s parent)r ->forall b len a,YV r b len ->YC b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YC in Cell;split;[lia|].
intros base0 k Alloc;pose proof(Away base0 k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
refine(YhKh x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r I;exact(A1 r(proj2(Sub r I))). }
refine(YgWA s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
*apply Early;unfold YC in B;lia.
*apply Early;unfold YC in T;lia.
*apply LK;right;right;now left.
*apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcI s hp _ _ _ _ Rep Base Wide b len S)))).
*apply Early;unfold YC in J;lia.
Qed.
End Qbzk.
Module Qbzl.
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
Import QbbR Qb4l Qbzk QFj QbWU Qas Qjm Qb0 QH5 QT QU QxH Qvx QbQw Qao QaE QQ QuO Qab QN Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Storage.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation frozen:=(fun x s:state 64 F=>fun p=>packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
Lemma YhKj(x s t:state 64 F)p hp top:table_heap_frame s t hp top -> (forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->frozen x s p ->frozen x t p.
Proof.
intros Frame Keys Live.
destruct(YMQ x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&Rows&Sep).
exact(YhKh x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(YxE s t hp top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Rows Frame Keys Before After)Sep).
Qed.
Lemma frozen_frame(x s t:state 64 F)p:Yj t=Yj s ->frozen x s p ->frozen x t p.
Proof.
intros Frame Live.
destruct(YMQ x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&Rows&Sep).
exact(YhKh x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(YcX s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Before After Frame Rows)Sep).
Qed.
Lemma YhKk(x s t:state 64 F)child bound account storage p:mapped s ->Ya s(strlit "child")child ->YH child ->Yfs s bound child account storage ->Ybh s child msg ->evaluate(Yiw,s)=(None,t) ->frozen x s p ->frozen x t p.
Proof.
intros M Ch Fr Access Links Call Live.
destruct(YMQ x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&R0&Sep).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yi2 s en bound child account storage eq_refl Access)as Ra.
assert(R1:YbL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L)by exact(YcX s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
refine(YhKh x(set_locals(locals s)last)p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ Sep).
refine(YcX last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(YgW4 en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L child bound account storage ret M After R1 Name Fr Ra Links Body).
Qed.
Lemma YhKl(x s t:state 64 F)p:memaddrs t=memaddrs s ->be t=be s -> (forall key,List.In key storage_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->frozen x s p ->frozen x t p.
Proof.
intros D B G W Live.
pose proof Live as(_& (_&_&_&_&_&_& (h&_&_&_&H&A&Cap&_) &_) &_).
refine(YhKj x s t p h h _ _ Live).
- constructor;[exact H|unfold Yn;rewrite G by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|apply G;cbn;tauto|apply G;cbn;tauto|exact D|exact B|].
intros;apply W;change(w2n h<=scratchStart)in Cap;lia.
- intros k I;apply G;cbn in I|-*;tauto.
Qed.
End Storage.
End Qbzl.
Module Qbzm.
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
Import QZ QT QBm QT8 QC5 Qyh Qao Qake QaG QqO QQ QUm QWx QzF QuO QSy QtH Qcn QJ QbEA QN QR7 Qad Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbc7 Qbzl Q9e Qbis QbWU Qas QZ QBm QC5 Qyh Qaa Qao QaG QqO QQ QzF QuO Qcn QN Qbc6 QR7 Qbzf QCf Qa3 Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YbJq(s u t:S)ev: (forall i,i=8 \/i=88 \/i=232 ->Yl u ev i=Yl s ev i) ->YYV u t ev ->YYV s t ev.
Proof. intros Keep(H&Z);split;[intros i I;rewrite H,Keep by exact I;reflexivity|exact Z]. Qed.
Lemma YhKm {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(YpE,s)=(None,t) ->forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRg s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros i I;unfold Yl;set(a:=(ev+n2w i)%w).
assert(Above:w2n ev<=w2n a)by(unfold a;rewrite frame_offset by(first[exact Fr|lia]);lia).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;unfold a in Eq;cbn in J;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUG s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdeM s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
Theorem YhKn(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YBc \/p=YuW) ->mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yi5 s ev ->r=None/\YYV s t ev.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YpE(YAk p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqu YpE(YAk p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YhKm s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yi5 u ev)by(unfold Yi5,Ybn in*;rewrite !Keep by auto;exact Fit).
assert(Paid:r=None/\globals t=globals u/\YYV u t ev).
{ destruct Q as[->| ->].
- exact(YhKb u t[YZ1 0]ev rec r Mu Fr(proj1 Iu)Fu Push Flow).
- exact(YhKb u t[YZ1 1]ev rec r Mu Fr(proj1 Iu)Fu Push Flow). }
split;[exact(proj1 Paid)|exact(YbJq s u t ev(fun i J=>Keep i ltac:(tauto))(proj2(proj2 Paid)))].
Qed.
Theorem creation_result_slots(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\YYV s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY8 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAp s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
destruct(YhKb x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Push Flow)as(E&_&Z).
split;[exact E|].
change(YYV s(Yj t)ev);rewrite End.
refine(YbJq s x z ev _ Z).
intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yo in Eq by lia;lia.
Qed.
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
Import Qbm5 QbWX QzT QbRb Qui QbmJ QbxY Qbzf Qbzm Q9e Q97 Qb2 Qas Qb0 QZ QU QC5 Qyh Qmo Qc5 Qaa Qao QfB QbN QaG QbE QqO QaE Qos QUD QQ QLb QP8 QzF QuO QbAM Qaz QX4 Qab QsB QeC QN Qds Qap QdS QUX.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKo(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in Yfj bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yki,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YYV s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygvf s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaC YE Yiw u)as(k&W).
destruct(Yf6L s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
destruct(YhKn c v YBc parent previous o bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR&Done).
split;[exact NoneR|refine(YbJq s c v parent _ Done)].
pose proof(YI _ _ _ _ Roll Mu)as Ma.
pose proof(YNE a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros j J;unfold Yl;rewrite Keep.
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhKp(u c:S)child parent previous:let builder:=BuilderKeyBuffer buf in YH parent ->mapped u ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,c) ->forall i,i=8 \/i=88 \/i=232 ->Yl c parent i=Yl u parent i.
Proof.
intros builder Fr Mu Above Ch Iu Cu Pu Logs Fu Succ.
assert(Site:QbAM.Yf72 u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(Yfz1 u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf73 u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&_&_&Fields&_).
pose proof(proj1 L)as(H&Al&Max&_).
destruct(YhHH u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ)as(_&l&Sl&Sc&_).
intros i[->|[->| ->]];[apply Fields;cbn;tauto|congruence|apply Fields;cbn;tauto].
Qed.
Theorem accounting_slots(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkQ x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8N bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Yki \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YYV s v parent.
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
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yew u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRX s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGl;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygve start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YhKo s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(Ygvg head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YhKn c v YuW parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR&Done).
split;[exact NoneR|refine(YbJq s c v parent _ Done)].
intros i I;rewrite(YhKp u c child parent previous Fr Mu Above Ch Iu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ i I).
unfold Yl;now rewrite Mem.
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
Import QOz Qa2 Qyh Qaa Qao Qb9 QfB QbDm QbA QaG QQ QbAf QJ QN QSd Qae Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhKq(x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Yti,x)=(None,s) ->evaluate(YjE,s)=(r,t) ->YcF x ev rec ->YcF t ev rec.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxc as(Calls&Glob&Body).
apply(YCX _ _ _ _ _ _(proj1 M)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK1:FLOOKUP(globals s)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr")).
{ exact(YbN _ _(YbK(strlit "heap_ptr")8)Yti ltac:(vm_compute;reflexivity)x s _(proj1 Mx)Copy). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbN _ _(YbK(strlit "heap_ptr")8)YjE ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(Yop x t ev rec Gi(eq_trans Dom Dx)_ _).
- intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite HK2,HK1;exact Ph|exact B].
- pose proof Gi as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros a A;rewrite HK.
+apply K;destruct(Yf8t x ev rec hp a(Yfh _ _ _ Gi)Fe H A);lia.
+destruct(YfQe x ev rec hp a(Yfh _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qbzo.
Module Qbzp.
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
Import Qb3 QmN QaQ QN Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKr(s:S)parent bs tx msg fence first q:Prop:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\w2n msg+176<=w2n b/\YC b len q/\ forall d k,YcH s parent d k ->w2n b+len<=w2n d.
Definition YhKs(s t:S)parent bs tx msg fence first:Prop:=forall q,YhKr s parent bs tx msg fence first q ->memory t q=memory s q.
Lemma YhKt(s:S)parent bs tx msg fence first q:YhKr s parent bs tx msg fence first q ->w2n q+8<=scratchStart.
Proof.
intros(owns&b&len& (h&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &Held&_& (Lo&Hi) &_).
destruct(Bounds b len Held)as(_&_&Limit);change(w2n h<=scratchStart)in Max;lia.
Qed.
Lemma YhKu(s u t:S)parent bs tx msg fence first:Ycb s u bs tx msg fence first -> (forall b len,YcH u parent b len ->YcH s parent b len) ->YhKs s u parent bs tx msg fence first ->YhKs u t parent bs tx msg fence first ->YhKs s t parent bs tx msg fence first.
Proof.
intros Pass Back First Second q Old.
rewrite<-(First q Old);apply Second.
destruct Old as(owns&b&len&R&Held&High&Cell&Gap).
exists owns,b,len;split;[exact(Pass owns R)|split;[exact Held|split;[exact High|split;[exact Cell|]]]].
intros d k A;exact(Gap d k(Back d k A)).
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
Import Qyh Qaa Qao Qb9 QbA QaG QQ QJ QN QSd Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhKv(s t:S)ev r:mapped s ->YH ev ->YF s ev ->evaluate(YjE,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxc as(Calls&Glob&Body).
apply(YCX _ _ _ _ _ _(proj1 M)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
intros;apply HK;lia.
Qed.
Lemma YhKw(x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Yti,x)=(None,s) ->evaluate(YjE,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory x a.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
intros a Low;rewrite(YhKv s t ev r M Fe Ev Run a Low);apply K;now left.
Qed.
End Qbzq.
Module Qbzr.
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
Import Qbzf QZ QBm Qag QU Qck Qcu QsL Qyh Qmo Qaa Qao Qb9 QbA QaG QK6 QQ QzF QuO QJ QN QBx QSd Qcs QcG QfB Qbzo Qbzp Qbzq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma slots_after(base0 x t:S)ev:YYV base0 x ev -> (forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yl t ev i=Yl x ev i) ->YYV base0 t ev.
Proof.
intros(K&h&c&H&C&L)Keep;split.
- intros i I;rewrite Keep by tauto;apply K;exact I.
- exists h,c;rewrite !Keep by auto;auto.
Qed.
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhKx(base0 x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Yti,x)=(None,s) ->evaluate(YjE,s)=(r,t) ->YYV base0 x ev ->YYV base0 t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxc as(Calls&Glob&Body).
apply(YCX _ _ _ _ _ _(proj1 M)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
refine(slots_after base0 x t ev Gi _).
intros i I;unfold Yl;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
Lemma YhKy(en s last:S)result parent prev kind bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcu.finish_body en Yeo s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (forall p v,(p=Yki \/p=YlU) ->evaluate(p,s)=(None,v) ->YxU v scratchStart(w2n prev)) -> (forall p v o,(p=Yki \/p=YlU) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YYV en v parent/\YcF v parent prev/\YhKs en v parent bs tx msg fence first) -> (exists rv,result=panSem.Return rv) /\YYV en last parent/\YcF last parent prev/\YhKs en last parent bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxT _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Yki \/p=YlU) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yki;now split;[left|].
- exists YlU;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
pose proof(proj1(Account p u _ Which Arm Flow))as Bad;discriminate Bad.
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yno Yti ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
destruct(Account p u None Which Arm(or_introl eq_refl))as(_&Slots&Packet&Keep).
split;[now exists rv|split].
2:{ split.
2:{ intros q Old;rewrite(YhKw u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release(q:word 64) (YhKt en parent bs tx msg fence first q Old)).
exact(Keep q Old). }
exact(YhKq u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release Packet). }
exact(YhKx en u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release Slots).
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
Import Parameters.
Import SourceSemantics.
Import QOz QeU QtN QYz Qbzf QZ QT Qaa Qao QfB QaG QaY QQ QdM Qej QAt QbAf Qcn QJ QCf QmL QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YG1(s:S)ev rec:=exists l,Yl s ev 88=panSem.Word l/\YDP s ev rec l.
Lemma push_full(s t:S)ev rec rv:mapped s ->YH ev ->YF s ev ->Yg8 s ev ->Yi5 s ev ->YG1 s ev rec ->YcF s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->YcF t ev rec.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit(l&Slot&Place)Full Width Run.
unfold Yi5,Ybn in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YdfM s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(Yfh s ev rec Full)as Pair.
refine(Yop s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low;rewrite G;auto.
- intros a Own.
apply(Y0x s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+assert(Apart:(forall q,Yl s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YTI s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold YmA;lia.
+destruct(Yf8t s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
intro Eq;subst a;destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Pf.
rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhKz(s t:S)args ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->Yi5 s ev ->YG1 s ev rec ->YcF s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YcF t ev rec.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Place Full Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
pose proof(push_full en z ev rec _ M Fr Ev Stack Bank Place Full Width Body)as Post.
refine(Yop z _ ev rec Post eq_refl _ _);intros;assumption||reflexivity.
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
End Qbzs.
Module Qbzt.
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
Import QOz Qbc7 Qbzm Qbzs Q9e Qbis Qas QUO QZ QBm QT8 QC5 Qyh Qaa Qao Qake QfB QbDm QaG QqO QQ QUm QWx QzF QuO QwD QSy Qcn Qab QCf QbEA QN Qa3 Qbc6 Qae QR7 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhL0(s t:S)ev rec: (forall i,i=8 \/i=88 \/i=232 ->Yl t ev i=Yl s ev i) ->YG1 s ev rec ->YG1 t ev rec.
Proof.
intros Keep(l&Slot&Pl);exists l;split;[rewrite Keep by auto;exact Slot|].
intros base cap;rewrite !Keep by auto;apply Pl.
Qed.
Lemma YhL1(s:S)ev rec hp a:YcF s ev rec ->YH ev ->Yn s hp ->Yev s ev a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w.
Proof.
intros F Fr Hp A j J Eq;subst a.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct(YfQe s ev rec hp _(Yfh _ _ _ F)Fr Hp A)as[E|[E|E]];try apply(f_equal w2n)in E;cbn in J;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhL2(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(YpE,s)=(None,t) ->YcF s ev rec ->YcF t ev rec.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRg s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intro Full.
refine(Yop s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low(h&Ph&B);unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists top;split;[exact Hst|lia].
- intros a Own.
pose proof(YhL1 s ev rec hp a Full Fr Ptr Own)as Sep.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
+destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
+pose proof(YUG s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdeM s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[|exact Sep].
destruct(YzO s ev rec hp a(Yfh _ _ _ Full)Fr Ptr Own)as[H|[H|[->| ->]]].
*now left.
*right;change scratchStart with(w2n Yy)in H;lia.
*right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy<=w2n ev)in Low;lia.
*right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy<=w2n ev)in Low;lia.
Qed.
Theorem YhL3(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YBc \/p=YuW) ->mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yi5 s ev ->YG1 s ev rec ->YcF s ev rec ->YcF t ev rec.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq YpE(YAk p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqu YpE(YAk p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YhKm s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yi5 u ev)by(unfold Yi5,Ybn in*;rewrite !Keep by auto;exact Fit).
intros Log Full.
pose proof(YhL0 s u ev rec(fun i J=>Keep i ltac:(tauto))Log)as L.
pose proof(YhL2 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData Full)as F.
destruct Q as[->| ->].
- exact(YhKz u t[YZ1 0]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
- exact(YhKz u t[YZ1 1]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
Qed.
Theorem YhL4(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YG1 s ev rec ->YcF s ev rec ->YcF t ev rec.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY8 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAp s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros Log Full.
assert(Lx:YG1 x ev rec).
{ refine(YhL0 s x ev rec _ Log);intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yo in Eq by lia;lia. }
assert(Fx:YcF x ev rec).
{ pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yop s x ev rec Full Dx _ _);[intros low;rewrite G;auto|].
intros a A;exact(Clear a(YhL1 s ev rec hp a Full Fr H A)). }
change(YcF(Yj t)ev rec);rewrite End.
exact(YhKz x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Lx Fx Push Flow).
Qed.
End Qbzt.
Module Qbzu.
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
Import QOz Qa2 Qyh Qaa Qao Qb9 QfB QbDm QbA QaG QQ QJ QN Qae Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhL5(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->evaluate(YjE,s)=(r,t) ->YcF s ev rec ->YcF t ev rec.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxc as(Calls&Glob&Body).
apply(YCX _ _ _ _ _ _(proj1 M)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbN _ _(YbK(strlit "heap_ptr")8)YjE ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(Yop s t ev rec Gi Dom _ _).
- intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite HK2;exact Ph|exact B].
- pose proof Gi as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros a A;apply HK.
destruct(YfQe s ev rec hp a(Yfh _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qbzu.
Module Qbzv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaMb QT Qag QU Qck Qmo Qao QfB QaG Q29 QdO QQ Qac Qaf QbAE QJ QbD Qab Qaj QlW Qnc QaMU QN QaT Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
  Lemma YhL6 {F}(x y:state 64 F)parent prev:mapped x ->mapped y ->Yx y=Yx x ->YcF x parent prev ->YcF y parent prev.
Proof.
intros M N Data Full.
refine(Yop x y parent prev Full(YBf x y M N)_ _).
- intros low;rewrite(f_equal snd Data:globals y=globals x);auto.
- intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.
Theorem YhL7 {F}(start s t:state 64 F)parent prev hp:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydm start Yoc s ->YcF s parent prev ->evaluate(Yoc,s)=(None,t) ->YcF t parent prev.
Proof.
intros M Fr Ev Hp Limit At Initial Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(I:=fun u:state 64 F=>forall x:state 64 F,mapped x ->Yx x=Yx u ->YcF x parent prev).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data Old a Ma E;apply Old;[exact Ma|now rewrite E]. }
refine(YbND Ydm start I Yaan YKZ Same eq_refl _ s None t At _ Run Logic.I t(YI _ _ _ _ Run Ms)eq_refl).
2:{ intros a Ma E;exact(YhL6 s a parent prev Ms Ma E Initial). }
unfold YKZ,Yaam;cbn[fst snd];apply YbN6.
- apply YbNA;[exact Same|reflexivity|].
intros x body ls rt r z Site Before Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ynj Ydm=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydm start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf6b start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yf8U en z parent prev entry cursor rv(Before en Mx eq_refl)Mx Fr H Hi Earg Lg Body)as Post.
intros a Ma E;exact(YhL6 z a parent prev(YI _ _ _ _ Body Mx)Ma E Post).
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Yn2 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCa F _ Yx(fun _=>false)_ _ _ x z r(YJ _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qbzv.
Module Qbzw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qlk QUg QaD Qbzv QaMb QZ Qta QT Qag Q8K Qck Qmo Qaa Qao QfB Qam QbDm QaG QdO QQ Qac Qaz Qo9 Qaf QJ Qaj Qbu Q4E Qnc QN Qap QaT QbAC QiF Qae QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match Yuh with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Lemma YhL8(start s t:S)parent previous hp rv:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydm start YWB s ->Yn s hp ->aligned 3 hp ->YcF s parent previous ->evaluate(YWB,s)=(Some(panSem.Return rv),t) ->YcF t parent previous.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YfQo _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&A1&B1&Me1&G1&D1&E1).
destruct(YfQo _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&A2&B2&Me2&G2&D2&E2).
destruct(YfQo _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&A3&B3&Me3&G3&D3&E3).
destruct(YfQo _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&A4&B4&Me4&G4&D4&E4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yoc Yuh,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydm start(Seq Yoc Yuh)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(YdA Yoc Yuh _ _ _ ltac:(intros a b v E;exact(YfF Yoc eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcV _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ynj Ydm=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL6 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yp4 in End;subst u4.
destruct(YaC YE union_site b)as(j&W).
destruct(YBE _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydm start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf7x start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yl en parent 136=panSem.Word dst).
{ unfold Yl;rewrite Eq,Mem;apply Qbu.loaded_word. }
assert(Fe:YcF entry parent previous).
{ refine(Yop s entry parent previous Full eq_refl _ _);intros;assumption||reflexivity. }
pose proof(YhL7 start entry mid parent previous hp M Fr Ev Hp Hi ALoop Fe Loop)as Pmid.
destruct(Yf6U Yoc entry mid hp None ltac:(vm_compute;reflexivity)Men H Al Hi Loop Logic.I)as(cursor&Ptr&Align&Span).
assert(Fen:YcF en parent previous).
{ refine(Yop mid en parent previous Pmid De _ _).
- intros low;rewrite Ge;auto.
- intros a Own;apply Cell.
destruct(YfQe mid parent previous cursor a(Yfh _ _ _ Pmid)Fr Ptr Own)as[->|[->|Low]].
+intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+intro Eq0;subst a;pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M AUbody)as Me.
pose proof(Yf8g en fin parent previous dst val Me Fr D Target Fen Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
refine(YhL6 fin t parent previous(YI _ _ _ _ Body Me) (YI _ _ _ _ Run Mu)_ Post).
unfold Yx;now rewrite Mt,Gt.
Qed.
End Qbzw.
Module Qbzx.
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
Import Qlk Qbzv Qbzw Quz QZ QT QU Qmo Qaa Qao QfB QbDm QQ QwD Qac Qaz Qbm QJ Qaj QaS Q4E QY QN QBx Qap QbDn QPy QiF Qae Qba Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhL9(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcF s parent prec ->evaluate(Ydm,s)=(None,t) ->YcF t parent prec.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbO4 Ydm s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaC YE Ydm s)as(k&W).
destruct(YBE _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=YaxU s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLG parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,YaxU;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfQh en z parent child rv(proj1 Me)Evc Chc Sep)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycn en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(YfQZ s u parent child YWB(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep&G&_&_).
pose proof(YbJ _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.
pose proof Fr as(Pf&_&_);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YB8 parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YB8 parent(parent+n2w 136)%w/\YB8 parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals u))by(intros low Lw;unfold YaK in*;rewrite G;exact Lw).
assert(KO:forall a,Yev s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YfQe s parent prec hp0 a(Yfh _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(Yop s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yn u hp0)by(unfold Yn;rewrite G;exact H0).
pose proof(YhL8 s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as Post.
refine(YhL6 last _ parent prec(YI _ _ _ _ Cut(path_mapped _ _ _ _ Ms Au)) (YI _ _ _ _ Run Ms)_ Post).
unfold Yx;cbn[set_locals memory globals];rewrite Mz,Gz;reflexivity.
Qed.
End Qbzx.
Module Qbzy.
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
Import QaC Qbc7 Qbxd Q9e Qbis Qas Qjm Qb0 QH5 QZ QT QBm Q8d QU QxH Q7t QC5 Qyh Qaa Qao QaG QqO Qbn QQ QzF QuO QbDo Qaz Qcn QaK Qnl QaQ QN Qat Qap QLm Qbc6 Qae QR7 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhLA(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in(p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a h,Yn s h ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq YpE(YAk p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqu YpE(YAk p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhHS s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAk p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
intros a h H Bound.
destruct Step as[Ptr _ _ Span _ _ _ _ Older].
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
change(w2n Yy)with scratchStart in Span.
rewrite(Keep a ltac:(lia));exact(Older a Bound).
Qed.
Theorem YhLB(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY8 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAp s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
Lemma YhLC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->Yfs s bound child account storage ->Ybh s child msg ->evaluate(Yiw,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall owns,Y7 s bs tx msg fence first owns ->forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call L owns Rt b len a Held Cell.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaC YE(Yh guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yrm s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfQi en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yi2 s en bound child account storage eq_refl Access)Links(Yje s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End Qbzy.
Module Qbzz.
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
Import Qbx7 QzT Qbzn Qbzr Qbzf Qbzm Q9e Qbis QbOU Q97 Qas QZ QBm Qag QU QC5 QXw Qck Qcu QsL Qyh Qmo Qaa Qao Qb9 QfB QbA QaG QqO QK6 QQ QuO QX4 QJ Qab QeC QN Q8T Qbc6 QcG Qbzs Qbzt Qbzu Qbzx QUD Qbzp Qbzq Qbzy QbbU Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLD(en s last:S)result parent prev child empty bs tx msg fence first(Q:word 64->Prop):mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcu.finish_body en Yeo s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (forall p x v o,Yj x=Yj s ->Ya x(strlit "child")child -> ((Yl s child 160<>panSem.Word(n2w 0) /\p=Yki) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAw)) ->reached Qcu.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\YYV en v parent/\YcF v parent prev/\(forall q,YhKr en parent bs tx msg fence first q ->Q q ->memory v q=memory en q)) -> (exists rv,result=panSem.Return rv) /\YYV en last parent/\YcF last parent prev/\(forall q,YhKr en parent bs tx msg fence first q ->Q q ->memory last q=memory en q).
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGU Qcu.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as(E0&Live&Packet&Keep).
destruct Cases as[(-> &Release&rv&Return)|(E& -> &_)];[|congruence].
split;[now exists rv|].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
split;[refine(slots_after en v last parent Live _)|].
2:{ split.
2:{ intros q Old Sel;rewrite(YhKv t last parent _ Mt Fr Ev Release q(YhKt en parent bs tx msg fence first q Old)).
rewrite(f_equal memory Frame:memory t=memory v);exact(Keep q Old Sel). }
refine(YhL5 t last parent prev _ Mt Fr Ev Release _).
change(YcF(Yj t)parent prev);rewrite Frame;exact Packet. }
intros i I;unfold Yl;rewrite<-(f_equal memory Frame:memory t=memory v).
refine(YhE YjE t _(proj1 Mt)_(YjE,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yaxc as(Calls&Glob&Checked).
apply(YCX _ _ _ _ _ _(proj1 Mt)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Checked).
intros j[<-|[]]Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YhLE(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YAw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YG1 u parent previous ->o=None/\YYV u v parent/\YcF v parent previous/\YhKs u v parent bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqu Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfyz head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAp u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
intro L.
pose proof(YhKp bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu Logs Fu Succ)as S0.
destruct(creation_result_slots c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok)as(E&End).
split;[exact E|split;[exact(YbJq u c v parent S0 End)|]].
split.
2:{ intros q Old.
rewrite(YhLB c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok q(YhKt u parent bs tx msg fence first q Old)).
destruct Old as(owns&b&len& (h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &Held&_& (Lo&Hi) &BeforeParent).
destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(H&_).
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Bounds b len Held)as(_&_&Limit).
refine(YgW9 u c child parent previous bs pl rows n bo arr tx log builder msg fence first _ Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm Lay Succ q _).
right;split;[lia|];intros d k Alloc;left;specialize(BeforeParent d k Alloc);lia. }
refine(YhL4 c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok(YhL0 u c parent previous S0 L)_).
destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(H&Al&Max&_).
exact(YhL9 u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Qbzz.
Module Qc00.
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
Import QaC QOz QUO Qjm Qb0 QH5 QT Q8d Qa2 QU QxH Qaa Qao QfB QQ QuO QbDo Qaz QeC Qma QaK Qnl QN Qap Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma YhLF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->Yfs s bound child account storage ->Ybh s child msg ->evaluate(Yiw,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall p r,YH p ->YcF s p r ->Ycx s bs tx msg fence first[(p,r)] -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YcF t p r.
Proof.
intros M Ch Fr Access Links Call L p r Fp Full(owns&Rt&Res)High.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
assert(Heap:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbN _ _(YbK(strlit "heap_ptr")10)Yiw ltac:(vm_compute;reflexivity)s t _(proj1 M)Call). }
refine(Yop s t p r Full(proj1(evaluate_invariants _ _ _ _ Call))_ _).
- intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite Heap;exact Ph|exact B].
- intros a Own.
pose proof(Yfh s p r Full)as Pair.
destruct(YzO s p r hp a Pair Fp H Own)as[Old|[Band|[->| ->]]].
2:{ apply High;lia. }
2,3:apply High;pose proof Fp as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
destruct(YK6 s p r hp a Pair Fp H Own Old)as(b&len&Seg&Cell).
pose proof(proj1(Res p r(or_introl eq_refl)b len Seg))as Held.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaC YE(Yh guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yrm s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfQi en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yi2 s en bound child account storage eq_refl Access)Links(Yje s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
exact(Keep b len a(or_introl Held)Cell).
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
Import QOz QbWX QbmJ Qbzs Qbzt Qc00 Q9e Qas Qjm Qb0 QZ QU QC5 Qaa Qao QfB QbDm QaG QbE QqO Qos QQ QuO Qaz QeC QN Qap QUX Qae QcN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLG(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in Yfj bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yki,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Ycx u bs tx msg fence first[(parent,previous)] ->YG1 u parent previous ->YcF u parent previous ->YcF v parent previous.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygvf s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaC YE Yiw u)as(k&W).
destruct(Yf6L s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
intros Res Log Full.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p).
{ injection View as Mem Dom Be;intros;rewrite Mem;now apply High. }
assert(Fa:YcF a parent previous).
{ injection View as Mem Dom Be.
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhLF u a bs pl rows n bo arr tx log builder msg fence first child bound x y Mu Ch Fc Ru(Yox s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))parent previous Fr Full Res Keep). }
pose proof(YI _ _ _ _ Roll Mu)as Ma.
pose proof(YNE a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Wc.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ord:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
refine(YhL3 c v YBc parent previous o bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
- refine(YhL0 u c parent previous _ Log).
intros j J;unfold Yl;rewrite Wc.
+apply Keep;rewrite Ord by lia;lia.
+intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Ord in Eq by lia;lia.
- refine(Yop a c parent previous Fa(proj1(evaluate_invariants _ _ _ _ Account))_ _).
+intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite(Y92 a c None _(proj1 Ma)Account);exact Ph|exact B].
+pose proof Fa as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Own;apply Wc;intros i I Eq;subst q.
destruct(YfQe a parent previous hp _(Yfh _ _ _ Fa)Fr H Own)as[E|[E|E]];try apply(f_equal w2n)in E;cbn in I;rewrite !Ord in E by lia;lia.
Qed.
End Return.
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
Import Qbm5 QbWX QzT QbRb Qui QbmJ Qbzn Qbzx Qc01 Qbzs Qbzt Q97 Qb2 Qas QZ QU Qyh Qc5 Qaa QfB QbN QaG QbE QqO QaE QUD QQ QLb QP8 QzF QuO QX4 Qab QsB QeC QN Qds QdS Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLH(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkQ x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8N bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Yki \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YcF v parent previous.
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
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yew u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRX s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGl;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygve start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
assert(Lu:YG1 u parent previous).
{ pose proof(proj1(proj1(proj1 Bx)))as(_&All).
destruct(All child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhL0 x u parent previous _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yl;rewrite Mem;apply(proj1 Prot).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Which as[->| ->].
- exact(YhLG bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow Cu Lu Pu).
- destruct(Ygvg head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhL3 c v YuW parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
+refine(YhL0 u c parent previous _ Lu).
exact(YhKp bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ).
+destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Max&_).
exact(YhL9 u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Return.
End Qc02.
Module Qc03.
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
Import QbWX QbmJ Qbzy Q9e Qas Qjm Qb0 QZ Qa2 QU QC5 Qao QaG QbE QqO Qos QQ Qjh QuO Qaz QaQ QN Qat Qap QUX Qae QcN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLI(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in Yfj bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yki,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall owns,Y7 u bs tx msg fence first owns ->forall b len q,owns b len ->YC b len q ->memory v q=memory u q.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygvf s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaC YE Yiw u)as(k&W).
destruct(Yf6L s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
intros owns Rt b len q Held Cell.
pose proof Rt as(h&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b len Held)as(_&_&Limit).
assert(Below:w2n q+8<=w2n h)by(unfold YC in Cell;lia).
change(w2n h<=scratchStart)in Max.
assert(Keep:memory a q=memory u q).
{ injection View as Mem Dom Be.
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhLC u a bs pl rows n bo arr tx log builder msg fence first child bound x y Mu Ch Fc Ru(Yox s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))owns Rt b len q Held Cell). }
pose proof(YI _ _ _ _ Roll Mu)as Ma.
assert(Hc:Yn c h).
{ unfold Yn;rewrite(Y92 a c None _(proj1 Ma)Account).
rewrite(YbN _ _(YbK(strlit "heap_ptr")10)Yiw ltac:(vm_compute;reflexivity)u a _(proj1 Mu)Roll);exact H. }
rewrite(YhLA c v YBc parent previous o bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q h Hc Below).
rewrite<-Keep;apply(YNE a c parent None(proj1 Ma)(proj1(proj1 Ia))Account).
intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia].
Qed.
End Return.
End Qc03.
Module Qc04.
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
Import Qbm5 QbWX Qbxn QzT QbRb Qui QbmJ Qc03 Qbzy Q97 QbbU Qb2 Qas QZ QU Qyh QmN Qc5 QfB QbN QaG QbE QqO QaE QUD QQ QLb QP8 QzF QuO QX4 Qab QsB QeC Qnl QaQ QN Qat Qds QdS QbAC Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLJ(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkQ x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8N bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Yki \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall owns,Y7 s bs tx msg fence first owns ->forall b len q,owns b len ->YC b len q -> (forall d k,YcH s parent d k ->w2n b+len<=w2n d) ->memory v q=memory s q.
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
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yew u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRX s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGl;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygve start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
intros owns Rt b len q Held Cell BeforeParent.
assert(Ru:Y7 u bs tx msg fence first owns).
{ refine(Yje s u _ _ _ _ _ _ Rt Dom Byte _(fun a _=>ltac:(now rewrite Mem))).
intros k I;apply Keys;right;exact I. }
rewrite<-Mem.
destruct Which as[->| ->].
- exact(YhLI bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow owns Ru b len q Held Cell).
- destruct(Ygvg head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Max&_).
destruct(Yf6V u c hp Mu H Al Max Succ)as(top&Pt&_&Span).
assert(Below:w2n q+8<=w2n hp).
{ destruct Ru as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Bounds b len Held)as(_&_&Limit);unfold YC in Cell;lia. }
rewrite(YhLA c v YuW parent previous o bs pl rows n bo arr tx log buf msg fence first(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q top Pt ltac:(lia)).
refine(YgW9 u c child parent previous bs pl rows n bo arr tx log builder msg fence first _ Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu hp old fresh warm L Succ q _).
right;split;[exact Below|];intros d k Alloc;left.
specialize(BeforeParent d k(YhHi u s parent d k(eq_sym Mem)Alloc)).
unfold YC in Cell;lia.
Qed.
End Return.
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
Import Qbm5 QbxA QzT QbRb Qui Qbzn Qbzr Qbzf QXd Qcu QaE QQ QbRf Qab QN QfB Qc02 Qbzp Qc04.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhLK(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YsA x en child rec parent prev kind message rest ->YkQ x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg8N bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (exists rv,result=panSem.Return rv) /\YYV en z parent/\YcF z parent prev/\YhKs en z parent bs tx msg fence first.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Y en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
change((exists rv,result=panSem.Return rv) /\YYV en(Yj z)parent/\YcF(Yj z)parent prev/\YhKs en(Yj z)parent bs tx msg fence first).
rewrite<-End.
refine(YhKy en u last result parent prev kind bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhGW head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
destruct(accounting_slots bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm)as(N&Slots).
split;[exact N|split;[exact Slots|]].
split.
+exact(YhLH bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
+intros q(owns&b&len&R&Held&_&Cell&Gap0).
exact(YhLJ bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm owns R b len q Held Cell Gap0).
Qed.
End Return.
End Qc05.
Module Qc06.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QmC QcD Qbgf QbXI QbXH Qb4k QnK Qyu QzT Qb3 Qui QbOH QDp QbbN Qas QZ Qag QU QDO QjD QzJ Qb4g Qxr QaE Qng QQ Qab Qcy QjN QaK QN Qat Qau Qoq Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R:= (fun s prior=>Ysg s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Lemma YhLL prior e w:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj e=Yj x ->witer Qng.journal_guard Qng.journal_body e w ->Yj y=Yj w ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Fe W Fw Rm.
apply(YKk w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YKk x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YerV e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Replay.
Import Parameters.
Theorem YhLM {F}(start x y e w:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Yj e=Yj x ->witer Qng.journal_guard Qng.journal_body e w ->Yj y=Yj w ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->YkQ x y ->YJW x y log ->Ycb x y bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ exists ws item,Yaz x ws item/\Yaz y ws item/\Ylc pl bs msg item.
Proof.
intros M Low Before After Ord Fe W Fw Byte Key(_&_&Dom&Mono)Pass Preserve(ws&item&L&Work&PW&Placed&Loc&C&Gap&prior& (rn&State) &Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ynn ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YF5 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:Ysg x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YhLL x y bs pl rows n bo arr tx log address builder msg fence first prior e w M ltac:(lia)Ord Low Reg Before After Fe W Fw Rx)as Ry.
destruct(YgVv y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/Yoo ws item b len -> (forall a,YC b len a ->memory y a=memory x a) /\ (forall top r,Yn y top ->Ybi y top r ->Ygu prior(Yq r) ->forall c k,YV r c k ->YU b len c k)).
{ intros b len O.
refine(YgVx x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya9 x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YU in*;tauto. }
assert(New:Yaz y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(YiZ x y hp stop ws item Cache Grow Key Dom Byte _).
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YC,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YQl y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YU in*;tauto.
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YhLN(start x y:state 64 F)kb p:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (p=Y1u \/ (p=YcE/\exists child,Ya x(strlit "kind")(n2w 2) /\ Ya x(strlit "child")child/\Yl x child 160<>panSem.Word(n2w 0))) ->evaluate(p,x)=(None,y) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\ exists ws item,Yaz x ws item/\Yaz y ws item/\Ylc pl bs msg item.
Proof.
intros M Gx Lx Fit Before After Low Ord Which Run Layout.
assert(Path:exists e w,Yj e=Yj x/\ witer Qng.journal_guard Qng.journal_body e w/\Yj y=Yj w).
{ destruct Which as[->|(-> &child&K&Ch&Flag)].
- exact(YgkO x y M Run).
- exact(YgN3 x y child M K Ch Flag Run). }
destruct Path as(e&w&E&W&T).
destruct(YgN1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y e w M Gx Lx Fit Before After Low Ord E W T)as((_&Pres) &Prot&_&_&Pass).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(YhLM start x y e w bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb M Low Before After Ord E W T Byte _ Prot Pass Pres Layout).
refine(Yap _ _(proj1 decoder_keeps_ws) (p,x)(proj1 M)_ _ _ Run).
destruct Which as[->|(-> &_)];vm_compute;reflexivity.
Qed.
End Restore.
End Qc06.
Module Qc07.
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
Import QaC Qbgf Qc06 Qb4k Qb97 QFj QT QDN Qvx QbQw QmN Qao Qxr QaE Qng QQ Qab Qcy QjN QaQ QN Qat Qau Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Lemma YhLO {F}(p x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcH p parent b len ->YGJ x tx log b len.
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
  Lemma YhLP {F}(p s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yav(YcH p parent)r) ->packet_live p s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YDZ s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya9 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Lemma YhLQ {F}(p x en e w:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj e=Yj x ->witer Qng.journal_guard Qng.journal_body e w ->Yj en=Yj w ->YJW x en log -> (forall b len,YcH p parent b len ->exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live p en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ (forall b len,YcH p parent b len ->forall a,YC b len a ->memory en a=memory x a).
Proof.
intros M Tx Ord Low Regs Before After E W T Pass Own(prior&Rm&Fl&Clear).
assert(Keep:forall b len,YcH p parent b len ->Yerb en log b len(Ygu prior) /\ forall a,YC b len a ->memory en a=memory x a).
{ intros b len Old.
destruct(Own b len Old)as(owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YGJ x tx log b len).
{ apply(YhLO p x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf25 x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(Ygu prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Pass b len _ Lo Size FitAll G). }
split;[|intros b len A;exact(proj2(Keep b len A))].
exists prior;split;[|split;[exact Fl|]].
- exact(YhLL x en bs pl rows n bo arr tx log address builder msg fence first prior e w M Tx Ord Low Regs Before After E W T Rm).
- intros hp r Hp Ready Reg b len c k Alloc Seg.
exact(Yf27 en log b len _ hp r(proj1(Keep b len Alloc))Hp Ready Reg c k Seg).
Qed.
Lemma YhLR {F}(p x y:state 64 F)parent child bs pl rows n bo arr tx log address builder msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YOT x y child ->packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros Before After Fr R Live.
pose proof R as(G0&D&B&W).
destruct(YMQ p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)as(L&Rx&Apart).
pose proof Rx as(_& (_&_&_&_&_& (hp&os&fs&ws&H&Al&Cap&_) &_) &_).
refine(YhLP p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ Apart).
refine(YxE x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Rx _ ltac:(intros;now rewrite G0)Before After).
constructor;[exact H|unfold Yn;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(YgkM _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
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
Import QaC Qbgf QbXI Qc07 QbXH Qbgg Qbgh Q34 QnK QzT Qas QZ QT QU QPW Q7N QDO QW4 QjD Qcu QbQw QmN Qao QaG Qsy QaE QQ QJ Qab QaS QaQ QN Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>Y7 v bs tx msg fence first(YcH origin parked).
Local Lemma journal_region:YS bs pl rows n bo arr tx log builder fence first log YP.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.
Let LowFrame:=fun x y:state 64 F=> (forall low,YaK low(globals x) ->YaK low(globals y)) /\ (forall b len,YcH origin parked b len ->forall a,YC b len a ->w2n a+8<=scratchStart ->memory y a=memory x a).
Theorem YhLS(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->Good s ->Own s ->LowFrame s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(YgkN s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(YgkP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(YgkQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM6 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YgkO h u Mh Restore)as(e&w&E&W&T).
destruct(YgN1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkL u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOT u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
assert(Rt:Y7 h bs tx msg fence first(YcH origin parked)).
{ exact(proj1(YgkX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O). }
pose proof(proj2(YhLQ origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Mh ltac:(lia)Ord Low journal_region Before After E W T Pass(fun b len A=>ex_intro _ _(conj Rt A)) (YhLR origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior)))as Words.
split.
- rewrite(proj1 Change),<-(proj1 Fee);exact(proj2(proj2(proj2 High))).
- intros b len A a Cell L;rewrite(YgkM _ _ _ Fr Change a L),(Words b len A a Cell).
exact(YgkM _ _ _ Fr Fee a L).
Qed.
Theorem YhLT(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcE en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcE,en)=(None,mid) ->Good en ->Own en ->returned_deposit s en mid child message \/LowFrame en mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgN3 en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgN1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_&High&_&_&Pass).
split;[exact(proj2(proj2(proj2 High)))|].
intros b len Alloc a Cell L.
exact(proj2(YhLQ origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass(fun c k T=>ex_intro _ _(conj O T))La)b len Alloc a Cell). }
destruct(YgkW _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhLS en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qc08.
Module Qc09.
Import QcY Qd1.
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
Import QtN QLN Qbm5 Qbj2 Qbgi QbsG QnK QbsS Qbsc QzT Qbgc QbQu QdA Q62 QJD Qui Qbzn Qbzz Qc05 Qbzf Qbzm Qbgb Q9e Qbis QXd QcI Qb2 Qas QZ QT Qcu Qan Qaa QaG QbE QqO Qos QQ QLb QP8 Qa9 Qai Qcn QJ QaS QsB QN Qds QG QdS Qd3 Qad QfB Qc08 Qbzs Qbzt Qc01 Qbzl QbkK Qb3 Qbgh QUg QAt QaE Qab Qbzp Qc03 QbRt QmN QaQ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLU(s:S) (rest:list(word 64*word 64))bs tx msg fence first q:Prop:=exists p pr b len,List.In(p,pr)rest/\Y7 s bs tx msg fence first(YcH s p) /\ YcH s p b len/\YC b len q.
Definition YhLV(s z:S)parent rest bs tx msg fence first:Prop:=forall q,YhKr s parent bs tx msg fence first q ->YhLU s rest bs tx msg fence first q ->memory z q=memory s q.
Theorem YhLW(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->Yl3 s parent prev ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7I head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Y2X s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->YG1 s parent prev -> (exists rv,result=panSem.Return rv) /\YYV s z parent/\YcF z parent prev/\YhLV s z parent rest bs tx msg fence first.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail Fit Before After LogLow Addr Tail LogPlace.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Frame).
assert(Ae:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
pose proof(Ygre s bs tx msg fence first parent prev[]Chain Rlog)as Own0.
destruct(YhLT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parent s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parent Frame(Tail parent prev(or_introl eq_refl))) (Ya4 s en bs tx msg fence first Frame _ Own0))as[Bad|(Grow&LowCells)];[contradiction|].
pose proof(YgkZ s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMY child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkb s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAX s en mid bs tx msg(Yz0 s en bs tx msg Frame)Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfj bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqf mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5q mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkc s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRX mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
change((exists rv,result=panSem.Return rv) /\YYV s(Yj z)parent/\YcF(Yj z)parent prev/\YhLV s(Yj z)parent rest bs tx msg fence first);rewrite<-End.
refine(YhLD s u last result parent prev child ew bs tx msg fence first(YhLU s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yew x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yl3 x parent prev).
{ apply(YAp s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YhKo bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(E0&Slots).
split;[exact E0|split].
2:{ pose proof(Ygjy s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
split.
2:{ intros q Old(park&pr0&b&len&InRest&Own&Alloc&Cell).
destruct(YhLT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s park s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en park Frame(Tail park pr0(or_intror InRest))) (Ya4 s en bs tx msg fence first Frame _ Own))as[Bad|(_&Cells0)];[contradiction|].
rewrite(YhLI bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok _((proj1(proj2(proj2(proj2 Ix0))))_ Own)b len q Alloc Cell).
rewrite MemX,(Cells0 b len Alloc q Cell(YhKt s parent bs tx msg fence first q Old)).
now rewrite(f_equal memory Frame:memory en=memory s). }
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;rewrite(f_equal globals Frame:globals en=globals s)in Grow.
destruct(Grow low Bound)as(h&H&B);exists h;split;[|exact B].
rewrite(f_equal globals X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
assert(Dx:memaddrs x=memaddrs s)by exact(eq_trans(f_equal(@memaddrs _ _)X) (eq_trans(proj1(evaluate_invariants _ _ _ _ Pre))(f_equal(@memaddrs _ _)Frame))).
assert(KeepLow:forall b len,Qma.YeO s parent b len ->forall a,Qat.YC b len a ->QwD.Yev s parent a ->memory x a=memory s a).
{ intros b len Rel a C W;rewrite MemX,(LowCells b len(or_introl Rel)a C).
- now rewrite(f_equal memory Frame:memory en=memory s).
- destruct(YIc s parent prev b len a(Yfh _ _ _ Pk)Rel C)as(h&_&Bound&Cap).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(Ygph s x bs tx msg fence first parent prev Fr Dx GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)KeepLow)as(Cx&Px&_).
refine(YhLG bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Cx _ Px).
refine(YhL0 s x parent prev _ LogPlace);intros i I;unfold Yl;rewrite MemX;apply Slot;lia. }
refine(YbJq s mid y parent _ Slots).
intros i I;apply Slot;lia.
Qed.
Theorem YhLX input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YG1 s parent prev -> (exists rv,result=panSem.Return rv) /\YYV s z parent/\YcF z parent prev/\YhLV s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow LogPlace.
destruct(Yh7X input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMY child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqf mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5q mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRX mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
change((exists rv,result=panSem.Return rv) /\YYV s(Yj z)parent/\YcF(Yj z)parent prev/\YhLV s(Yj z)parent rest bs tx msg fence first);rewrite<-End.
refine(YhLD s u last result parent prev child ew bs tx msg fence first(YhLU s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yew x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAp s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygjy s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygph s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yfz2 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Lx0:YG1 x parent prev).
{ refine(YhL0 s x parent prev _ LogPlace);intros i I;unfold Yl;rewrite MemX;apply Slot;lia. }
destruct(YhLE head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok Lx0)as(E0&Slots&PacketY&KeepY).
split;[exact E0|split;[refine(YbJq s x y parent _ Slots)|split;[exact PacketY|]]].
2:{ intros q Old _.
refine(YhKu s x y parent bs tx msg fence first(proj1(proj2(proj2(proj2 Ix0))))_ _ KeepY q Old).
- refine(Y4d s x child parent prev _ Fr Ahead Pk).
intros a Bound;rewrite MemX;apply Hi;[destruct Fc as(Pf&_);lia|exact Bound].
- intros a(owns&b&len&Rt&O&H&C&_);rewrite MemX;exact(LowCells owns Rt b len O H a C). }
intros i I;unfold Yl;rewrite MemX;apply Slot;lia.
Qed.
Theorem YhLY input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkQ before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YG1 s parent prev -> (exists rv,result=panSem.Return rv) /\YYV s z parent/\YcF z parent prev/\YhLV s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LogPlace.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcC bs tx msg fence first s child).
{ refine(YghS bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhLX input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LogPlace).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhLZ input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkQ before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first -> (kind=n2w 2 ->YcC bs tx msg fence first before child/\Yl before child 112=panSem.Word message) ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Y2X s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) -> (exists rv,result=panSem.Return rv) /\YYV s z parent/\YcF z parent prev/\YhLV s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary Tail.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ enough(H:(exists rv,result=panSem.Return rv) /\YYV s z parent/\YcF z parent prev/\YhKs s z parent bs tx msg fence first).
{ destruct H as(Rv&Sl&Pk&W);split;[exact Rv|split;[exact Sl|split;[exact Pk|]]].
intros q Old _;exact(W q Old). }
refine(YhLK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
assert(LogPlace:YG1 s parent prev).
{ pose proof(proj1(proj1(proj1 Boundary)))as(_&All).
pose proof Return as(Chain&_&_&_&_&_&_&Fr&_).
destruct(All child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhL0 before s parent prev _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yl;apply(proj1 Protection).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhLY input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow LogPlace).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh6r start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhLW before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail Fit Before After Low Addr Tail LogPlace).
exact(Yh7J head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qc09.
Module Qc0A.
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
Import QnC QaC Qbvn Qb4k QnK QbRv QmI QbQy QbRt QzT Qbfu QbkK Qui QXd QcI Qas QfK QmN QlE QbN QaG QaE Qos QQ QhM Qab QeC QN Qa3 Qsf Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhLa(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj x=Yj pre ->clock x<=clock pre ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Ye2 bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->YsA pre en child rec parent prev kind message rest ->Y2X en((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Ypz x ep en High(Ynr ep en Same))as Hentry.
destruct(Yog bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(Yt9 start pre x X Cut Buffer)as Bank.
destruct(YA0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaH x child rec((parent,prev)::rest)).
{ unfold YaH;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(YhF pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros p pr I.
destruct(YhDz p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch Id)))))as((_&_&Logx) &_).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof(Yerh x ep en log Same Pass)as PassEnd.
assert(Single:Ycx x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(Ygre x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ymd _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:YpH x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(Y4d x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yg5w x ep en p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
intros b len Alloc;pose proof(Back b len Alloc)as Old.
split;[exact Old|exists(YcH x p);auto].
Qed.
End Entry.
End Qc0A.
Module Qc0B.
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
Import Qb4k Qb97 QnK QbRv QmI QbQy QzT Qbfu Qui QXd QcI Qas QdE QfK QmN QfB QbN QaG Qxr QaE Qos QQ QhM Qab Qma QN Qa3 Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Local Opaque evaluate Yi.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhLb(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj x=Yj pre ->clock x<=clock pre ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Ye2 bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->YsA pre en child rec parent prev kind message rest ->YyU en((parent,prev)::rest).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Ypz x ep en High(Ynr ep en Same))as Hentry.
destruct(Yog bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(Yt9 start pre x X Cut Buffer)as Bank.
destruct(YA0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaH x child rec((parent,prev)::rest)).
{ unfold YaH;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(YhF pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct Hentry as(H&_&D&Grow).
refine(Yf8Z x en root stack child rec _ h N Tl Ph D Grow _ _).
- intros a A;apply H;change(w2n Yy)with scratchStart;lia.
- intros p pr b len I Rel.
destruct(R p pr(or_intror I)b len Rel)as(O&_).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof Live as(prior&Rm&Fl&Clear).
assert(Old:YcH x p b len)by(now left).
destruct(Bounds b len O)as(Lo&Size&Fit0).
pose proof(packet_journal x p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live Old)as Apart.
pose proof(Yf25 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(Ygu prior)Rm Rt O Apart(fun _ T=>T) (fun top q P Ready0 Q d m S0=>Clear top q P Ready0 Q b len d m Old S0))as Group.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit0. }
exact(proj2(Yerh x ep en log Same Pass b len _ Lo Size FitAll Group)).
Qed.
End Entry.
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QnC Qbvn QbRv QmI QbRt QzT Qbfu QbkK Qui QXd Qas QmN QaG Qab QeC QN Qa3 Qsf Qad Qaa Qc09 Qbzi Qbvp Qbzp QfB Qma QZ Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qkf Qb3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhLc {F}(s t:state 64 F)ev parent previous:YpH s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcF s parent previous ->forall b len,YeO t parent b len ->YeO s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YCb s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YhLd(start x en z:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->Ye2 bs tx msg fence first x ->YsA x en child rec parent prev kind message rest ->YkQ x en ->Ycb x en bs tx msg fence first ->Ysx x ->YhLV en z parent rest bs tx msg fence first ->forall p pr,List.In(p,pr)rest ->YhKe en z p.
Proof.
intros(Head&_)Ready Target Hentry Pass.
destruct(Yog bs tx msg fence first x x eq_refl Ready)as(_&_&Fields&_).
pose proof(proj1 Target)as Ch.
destruct Target as(_&_&_&_&Floor&Gap&Above&Fp&_).
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros Order Kept p pr InRest b len Rel q Cell.
assert(I:List.In(p,pr)((parent,prev)::rest))by now right.
destruct(YhDz p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch Id)))))as((_&_&Logx) &_).
assert(Single:Ycx x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros other h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(Ygre x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ymd _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:YpH x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(Y4d x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
pose proof(Yd3 en bs tx msg fence first _ _ Back(Pass _ Own))as Re.
assert(Alloc:YcH en p b len)by now left.
apply Kept.
- exists(YcH en p),b,len;split;[exact Re|split;[exact Alloc|split]].
+destruct Single as(o&Rt&R).
exact(proj2(R p pr(or_introl eq_refl)b len(YhLc x en child p pr Hi Fr AboveP(Tl p pr I)b len Rel))).
+split;[exact Cell|].
intros d k ParentAlloc.
exact(proj2(proj1(proj1(Order child rec _ Ch)))d k(Y4d x en child parent prev Hi Fp Above(Tl parent prev(or_introl eq_refl))d k ParentAlloc)p pr InRest b len(Back b len Alloc)).
- exists p,pr,b,len;exact(conj InRest(conj Re(conj Alloc Cell))).
Qed.
End Qc0C.
Module Qc0D.
Import QcY Qd1.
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
Import QLN Qbm5 Qbbo Qbju Qbsg Qbsh QnK QzT Qbfu Qui Qbze Qbzj Qc09 QT Qan Qcp FrameIterationWork Qa4 QaE QaR QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Import Qbvp Qc0A QaJ QdA QZ Qc0B Qc0C.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhLe input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Ysx pre ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yar post=true ->YbH(dec_clock pre)post j ->YhKZ pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Ord Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh7c input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhKg start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Ord Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(Yh7b bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Yay _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YhLa start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
pose proof(YhLb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Packets.
pose proof(Ygqv bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
refine(conj Room(conj Entry _)).
assert(Loc:kind=n2w 2 ->YcC bs tx msg fence first pre child/\Yl pre child 112=panSem.Word message).
{ intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgX0 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct(YhLZ input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary Tail)as(Rv&Sl&Pk&Keep).
refine(conj Rv(conj Sl(conj Pk(conj Packets _)))).
exact(YhLd start pre en z child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Sep Ready Return Protection Pass Ord Keep).
Qed.
End Qc0D.
Module Qc0E.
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
Import QtN QYz QbsC QbY1 QnK QzT Qui Qbzg Qbgb QXd QcI QZ Qgj Qcu Qaa Qcp FrameIterationWork Qa4 QbN QaE QaR QQ QC0 QAt Qai Qb5 Qcn Qab QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLf(x y:S):Prop:=forall child rec p r tail,YaH x child rec((p,r)::tail) ->Ya7 y p r/\ Yvi y p r/\Yu1 y p r tail/\ exists l,YDP y p r l/\Yl y p 88=panSem.Word l.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhLg(x y:S)lower j:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock x ->mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->Yvm start x ->YhLf x y ->Yh6e head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j ->Yvm start y.
Proof.
intros Mstart Base U0 P0 Time M Gx Lx Fit Small Before After Low Addr Bank Full Next Credit Run On Clean.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Ypz x mid en(Ynr x mid Eq) (Ypz mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0F start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->Yvm start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
pose proof Parent as(Chain&_&_&_&Lo&ChildGap&Above&Fr&Gap&_).
destruct(Next child rec p r tail Chain)as(St&Ex&Pk&Slot).
assert(Placed:Ycr y)by(exists p,r;refine(conj Fr(conj _(conj Gap St)));lia).
destruct(Ygjz en z y p r bs tx msg fence first Small(YI _ _ _ _ Call Me)Placed Suffix Exit)as((_&Obs&_) &_).
refine(YhKc start x y lower child rec p r tail Mstart Base U0 P0 Time _ Full Chain _ St Ex Pk Slot).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock y<=clock x-1)in Ct;lia.
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt p);lia)|];lia. }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0E.
Module Qc0F.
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
Import Qbs1 QbY1 QnK QzT Qui Qbgb QXd QcI Qgj Qcu QlE Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz QJ Qab QN.
Import QfK Qbm5 QbxR QbxQ QbsC Qbvp Qbfu Q4y Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbze Qc0E Qa3.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhLh(x y:S)hp j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->Ywj start x bs tx msg fence first ->YhKZ x y ->Ye2 bs tx msg fence first x ->Ysx x ->Yn x hp ->Yh6e head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkQ x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->YhH3 x z p hp) ->YhLf x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Ypz x mid en(Ynr x mid Eq) (Ypz mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0F start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->YhLf x y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1&R1&Sp).
pose proof Current as(C2&R2&Sp2).
rewrite C1 in C2;injection C2 as<-;rewrite R1 in R2;injection R2 as<-.
pose proof(Ymx _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as<- <- <-.
destruct(Next child rec p r tail(proj1 Parent))as(St&Ex&_&_&Slot).
refine(conj St(conj Ex(conj _ Slot))).
exact(YhKa start x en z y child rec p r tail bs tx msg fence first hp Full Next(proj1 Parent)Protection Read Old Heap Small(YI _ _ _ _ Call Me)Suffix Exit(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0F.
Module Qc0G.
Import QcY Qd1.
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
Import QLN Qbm5 QbsC Qbbo Qbju Qbsg QnK QzT Qbfu Qui QT Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Import Qbsh Qbxw Qbxx Qbxy Qbvp Qcp Qa4 QaR Qae Qbxa Qbze Qc0E Qc0F.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhLi input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Ysx pre ->YhKZ pre post ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yar post=true ->YbH(dec_clock pre)post j ->YhLf pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh7c input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp&o&f&w&Ptr&_&Cap&_).
refine(YhLh start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YhHx start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(Yh7b bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Ygqv bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
apply(YhHO en z parent h bs tx msg fence first).
refine(YhHw input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0&_&_&_&H0&_&Limit&_);unfold Yn in H,H0;rewrite H in H0;injection H0 as<-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgX0 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qc0G.
Module Qc0H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnC Qvy Qb3 Qui QbgZ QXd QZ Qgz Qhw Qaa Qao QfB QaG Qbd QC0 Q4y QeC Qma QN Qa3 Qio Qsf Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhLj {F}(s t:state 64 F)ev parent previous:YpH s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcF s parent previous ->forall b len,YeO t parent b len ->YeO s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YCb s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YhLk(start x en y:S)child rec parent prev rest kind message bs tx msg fence first:Ywj start x bs tx msg fence first ->Yvm start y ->YsA x en child rec parent prev kind message rest ->YkQ x en ->Ycb x en bs tx msg fence first ->Ygjt en y parent prev bs tx msg fence first ->Ycx y bs tx msg fence first[(parent,prev)] ->Ywj start y bs tx msg fence first.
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
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
assert(O:Yei x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(YqG _ _ _ _ _ NP)as(Links&_).
pose proof(Yqs x y parent prev _ _ SpP Links O)as Sy.
pose proof(Ymx _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists(fun a n=>own a n \/X a n);split.
- exact(YiT y bs tx msg fence first own X Rt(Pres X(Pass X Old))).
- intros q v[Same|I]base len Rel.
+destruct(Single q v(or_introl Same)base len Rel);auto.
+destruct(Ymd _ _ _ _ _ NP q v I)as(Above&Fq).
assert(Hi:YpH x y parent).
{ intros a H;apply O;split;[now right|intro Bad;subst a].
rewrite Yo in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Reg q v(or_intror(or_intror I))base len(YhLj x y parent q v Hi Fq Above(Full q v(or_intror I))base len Rel));auto.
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
Import Qb3 Qui QbgZ Qgz Qao QfB Qbd QeC Qma QN Qa3 QbN QbwG Qbfu Qbbi QaQ QmN Qbxa Qbgb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhLl(s:S)ev b len d size:YeO s ev b len ->YeO s ev d size ->b=d/\len=size.
Proof.
intros(t&k&n&o&c&P&K&N0&O&C&Small&_& -> &End) (v&x&y&z&q&V&X&_&Z&Q&Bound&_& -> &Last).
rewrite P in V;injection V as<-.
rewrite K in X;injection X as<-.
rewrite O in Z;injection Z as<-.
rewrite C in Q;injection Q as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|lia].
Qed.
Lemma YhLm(s z t:S)child top ev rec tail bs tx msg fence first hp:YaH s child top((ev,rec)::tail) ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((child,top)::(ev,rec)::tail) ->YcF t ev rec ->Ycb s t bs tx msg fence first ->Ycb z t bs tx msg fence first -> (forall b len,YcH t ev b len ->YcH z ev b len) ->YhHL s z ev hp bs tx msg fence first ->Ycx t bs tx msg fence first[(ev,rec)].
Proof.
intros Chain(_&_&Saved&_) (X&Rt&Old) (tab&k&n&o&c&size&stride&Sl&Ready&_)Pass Last Back Origin.
destruct(classic(exists b len,YeO t ev b len))as[(b&len&Seg)|None].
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
destruct(New(proj1(YhEv t ev tab k n o c size stride Sl Ready h Ptr b len Seg)))as(H&Y&R&O).
split;[exact H|exists Y;exact(conj(Last Y R)O)]. }
destruct One as(H&Y&R&O);exists Y;split;[exact R|].
intros p r[E|[]]d width Rel;injection E as<- <-.
destruct(YhLl t ev b len d width Seg Rel)as[<- <-];auto.
Qed.
End Qc0I.
Module Qc0J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvp Qbfu Qgz QaG Qbz Qbd QAt Qcn QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbvr Qbgb QbxO QbxN Qui QQ Qao Qb5 Q4y QbxP Qab Qe0 Qgj.
Import Qc0H Qc0I QXd Qbxa Qb3 QbgZ QC0 QbYk.
Lemma YhLn(start s en z t:S)child top ev rec tail bs tx msg fence first hp kind message:Ywj start s bs tx msg fence first ->Yvm start t ->YsA s en child top ev rec kind message tail ->YkQ s en ->Ye2 bs tx msg fence first s ->w2n msg+176<=scratchStart ->mapped z -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj t=Yj u) ->YJv en z ev rec bs tx msg fence first ->Ycb s en bs tx msg fence first ->YhHL en z ev hp bs tx msg fence first ->Ywj start t bs tx msg fence first.
Proof.
intros Old Next Parent Prot Read Low M End Exit Pass Origin.
pose proof Next as((e&q&rest&rt&st&Post&Nt&Sp&_) &Xt).
pose proof(proj1 Post)as(E&R&_).
destruct(YaL _ _ _ Nt)as((Fr&Gap&_) &_).
assert(St:Ycr t).
{ exists e,q;exact(conj Fr(conj(YcS t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt&T) &_).
pose proof(proj1(Ygjz en z t ev rec bs tx msg fence first Low M St End Exit))as Fields.
refine(YhLk start s en t child top ev rec tail kind message bs tx msg fence first Old Next Parent Prot Pass Fields _).
pose proof Fields as(New&Obs&Pres&_).
pose proof New as(A&B&_);unfold YF in A,E.
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(proj1 Parent)as Current.
destruct Old as((_&Per) &All).
refine(YhLm s z t child top ev rec tail bs tx msg fence first hp Current Read(All child top _ Current) (proj1(proj1(proj2 T))) (Yfc s en t _ _ _ _ _ Pass Pres)_ _ _).
- assert(Id:YJv z z ev rec bs tx msg fence first).
{ refine(conj(proj1 Exit)(conj(proj1(proj2 Exit))(conj _(conj _(conj _ _)))));[intros a W;reflexivity|intros owns Rt;exact Rt|intros;reflexivity|intros;reflexivity]. }
exact(proj1(proj2(proj2(proj1(Ygjz z z t ev rec bs tx msg fence first Low M St End Id))))).
- intros b len Alloc.
refine(proj1(YhGy z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
+now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya7 u ev rec)by(change(Ya7(Yj u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhH0 h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
- intros b len Alloc;destruct(Origin b len Alloc)as[Prev|Fresh];[left|now right].
destruct(Per child top _ Current)as((l&_& (_&Tail&_) &_) &_).
refine(YgRG s en ev rec Fr(Tail ev rec(or_introl eq_refl))_ b len Prev).
intros p _ W;exact(proj1 Prot p W).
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
Import Parameters.
Import SourceSemantics.
Import Qbs1 QbY1 QnK QzT Qui Qbgb QXd QcI Qgj Qcu QlE Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz QJ Qab QN.
Import QfK Qbm5 QbxR QbxQ QbsC Qbvp Qbfu Q4y QC0 Qbxa Qb3 Qc0J QbxO QaG Qcn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhLo(start y z:S):Yvm start y -> (Yj y=Yj z \/exists(h u:S),mapped h/\Yj h=Yj z/\evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->forall ev rec,YF z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &Bank&Slot) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Obs:YF z e/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\ forall a,YhGz e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h&u&M&H&Run&Y)].
- unfold YF;rewrite<-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya7 u e r)by(change(Ya7(Yj u)e r);rewrite<-Y;exact St).
destruct(YhH0 h u e r M Fr Gap Su Run)as(Ah&Ch&Words).
unfold YF;rewrite<-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae&Cr&Words);unfold YF in Ae,A;rewrite A in Ae;injection Ae as<-;rewrite C in Cr;injection Cr as<-.
exists y,l;auto.
Qed.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhLp(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->Ywj start x bs tx msg fence first ->Yvm start y ->Ye2 bs tx msg fence first x ->Yh6e head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkQ x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->Ycb x en bs tx msg fence first/\exists hp,YhHL en z p hp bs tx msg fence first) ->Ywj start y bs tx msg fence first.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Ypz x mid en(Ynr x mid Eq) (Ypz mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0F start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->Ywj start y bs tx msg fence first).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(View:return_view z p r).
{ refine(YhLo start y z Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h&u&H&Catch&U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Call Me). }
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)as(Pass&hp&Back).
exact(YhLn start x en z y child rec p r tail bs tx msg fence first hp kind m Full Next Parent Protection Read Small(YI _ _ _ _ Call Me)Suffix Exit Pass Back). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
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
Import Parameters.
Import SourceSemantics.
Import Qbzl Qb2 Qas Qgj Qag Qf6 Qhy QbQw QbK QaG QaE QQ Qb5 Qab QsB QN QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Catch.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhLq(s t:state 64 F):mapped s ->Ycr t ->evaluate(YxM,s)=(None,t) ->Frozen s ->Frozen t.
Proof.
intros Ms Stack Run Storage.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_).
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s(set_locals(locals s)u)parked D Bt _(fun a L=>Words a ltac:(lia))Storage).
intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
Lemma YhLr(z t:state 64 F):mapped z ->Ycr t -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj t=Yj u) ->Frozen z ->Frozen t.
Proof.
intros M Pl[E|(h&u&H&Run&U)]Live.
- exact(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z t parked E Live).
- refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked U _).
refine(YhLq h u _ _ Run(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z h parked H Live)).
+change(mapped(Yj h));now rewrite H.
+change(Ycr(Yj u));now rewrite<-U.
Qed.
End Catch.
End Qc0L.
Module Qc0M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnC Qui QbgZ QZ Qgz Qaa Qao QfB QaG Qbd QC0 QeC QN Qa3 Qsf Qbz QbRt QmN QbQw Qas QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhLs {F}(s t:state 64 F)ev parent previous:YpH s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcF s parent previous ->forall b len,YcH s parent b len ->YcH t parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &c&P&Data&Cap&Small&Heap& ->)].
- left;apply(YCb t s parent tab b len);[rewrite High by lia;exact Tab|symmetry;apply(High parent 136);lia| |exact T].
intros i Ii;symmetry;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite L in P;injection P as<-.
right;exists l,c;rewrite(High parent 88 ltac:(lia)ltac:(lia)), (High l 0 ltac:(lia)ltac:(lia)), (High l 16 ltac:(lia)ltac:(lia)).
auto 8.
Qed.
Lemma YhLt(start en y:S)parent prev tail bs pl rows n bo arr tx log buf address msg fence first lo:Yvm start y ->YaH y parent prev tail ->Yei en y parent prev -> (forall p r,List.In(p,r)tail ->packet_live en y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->Y2X y tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((ev&rec&rest&root&stack& ((A&C&_) &_) &N&Sp&_) &All)Ch Obs Frozen.
destruct(All parent prev tail Ch)as((l&_& (_&Tl&_) &_) &_).
destruct Ch as(E&R&Chain).
unfold YF in E,A;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst rest.
assert(Hi:YpH y en parent).
{ intros a H;symmetry;apply Obs;split;[now right|intro Bad;subst a].
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros p r I.
destruct(Frozen p r I)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
intros h q P Q Reg b len d k Alloc.
exact(Apart h q P Q Reg b len d k(YhLs y en parent p r Hi Fr Above(Tl p r I)b len Alloc)).
Qed.
End Qc0M.
Module Qc0N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qvy Qui QbgZ QXd Qgz Qhw Qaa Qao QaG Qbd QC0 QN Qa3 Qio Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qc0L Qc0M Qbgb Qbz QQ Qb5 Qe0 Qgj Qab QbQw Qas QbRt QbN QaE.
Lemma YhLu(start x en z y:S)child rec parent prev rest kind message bs pl rows n bo arr tx log buf address msg fence first lo:Yvm start x ->Yvm start y ->YsA x en child rec parent prev kind message rest ->YkQ x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n msg+176<=scratchStart ->mapped z -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->YJv en z parent prev bs tx msg fence first -> (forall q v,List.In(q,v)rest ->packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->forall p b others,YaH y p b others ->Y2X y others bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(B&Per)Next Par(High&_)Before After Low M End Exit Frozen.
pose proof Next as((e&q&older&rt&st&Post&Nt&_) &_).
destruct(YaL _ _ _ Nt)as((F&Space&_) &_).
assert(St:Ycr y).
{ exists e,q;exact(conj F(conj(YcS y e q Post)(conj Space(proj1 Post)))). }
pose proof(proj1(Ygjz en z y parent prev bs tx msg fence first Low M St End Exit))as((A&Cur&_) &Obs&_).
clear e q older rt st Post Nt F Space.
pose proof Par as(Cs&_&_&_&Lo&Gap&CAbove&Fr&Room&_).
intros p b others(Ep&Rp&Sp1).
destruct B as(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_).
pose proof Cs as(E&R&Chain).
unfold YF in Ec,E,A,Ep;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
assert(O:Yei x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(YqG _ _ _ _ _ NP)as(Links&_).
pose proof(Yqs x y parent prev _ _ SpP Links O)as Sy.
pose proof(Ymx _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
refine(YhLt start en y parent prev _ bs pl rows n bo arr tx log buf address msg fence first lo Next(conj A(conj Cur Sy))Obs _).
intros f v I.
exact(YhLr bs pl rows n bo arr tx log buf address msg fence first lo Before After en f z y M St End(Frozen f v I)).
Qed.
End Qc0N.
Module Qc0O.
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
Import Qbs1 QbY1 QnK QzT Qui Qbgb QXd QcI Qgj Qcu QlE Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz QJ Qab QN.
Import QfK Qbm5 QbxR QbxQ QbsC Qbvp Qbfu Q4y QC0 Qbxa Qc0J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc0N QbRt QbQw Qas QbN Qa3.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Local Abbreviation Tails:=(fun y:S=>forall e c older,YaH y e c older ->Y2X y older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhLv(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->Ywj start x bs tx msg fence first ->Yvm start y ->Ye2 bs tx msg fence first x ->Yh6e head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkQ x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (forall q v,List.In(q,v)tail ->packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) \/Tails y) ->Tails y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Ypz x mid en(Ynr x mid Eq) (Ypz mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0F start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->Tails y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as[Keep|Direct];[|exact Direct].
exact(YhLu start x en z y child rec p r tail kind m bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1 Full)Next Parent Protection Before After Small(YI _ _ _ _ Call Me)Suffix Exit Keep). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0O.
Module Qc0P.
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
Import Qbc7 Qbxd Qbzl Q9e Qbis QbWU Qas QZ QBm Qa2 Q7t QC5 Qyh QbQw Qaa Qao QaG QqO QaE Qbn QQ QzF QuO Qcn QN QLm Qbc6 QR7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhLw(origin s t:S)parked p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow Init.
assert(Shape:p=Seq YpE(YAk p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqu YpE(YAk p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhHS s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAk p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbN k _(YbK k 8)(YAk p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked D B K Keep _).
exact(YhKj bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s u parked hp top Step(fun k I=>Saved k(or_intror I))Init).
Qed.
Theorem YhLx(origin s t:S)parked ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Init.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY8 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAp s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbN k _(YbK k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx)) (eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K _ Init).
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
End Qc0P.
Module Qc0Q.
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
Import Qbzl QbWU Qas Qa2 QC5 Qyh QbQw Qaa Qao Qb9 QbA QaG QaE QQ Qjh QJ QN QSd Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Suffix.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address(Qas.BuilderKeyBuffer buf)msg fence first lo).
Lemma YhLy(a c:state 64 F)parent:YH parent ->mapped a ->YF a parent ->evaluate(YoR,a)=(None,c) ->Frozen a ->Frozen c.
Proof.
intros Fr M A Account Live.
pose proof(Y92 a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After origin a c parked D B(fun k _=>Keys k)_ Live).
intros p Bound;apply(YNE a c parent None(proj1 M)A Account).
intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia].
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yti)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLz(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(YjE,s)=(r,t) ->Frozen s ->Frozen t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxc as(Calls&Glob&Body).
apply(YCX _ _ _ _ _ _(proj1 M)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked Dom Be Keys _ Gi).
intros;apply HK;lia.
Qed.
Lemma YhM0(x s:state 64 F) (ev rec:word 64):mapped x ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Yti,x)=(None,s) ->Frozen x ->Frozen s.
Proof.
intros Mx Gap Range Copy Gi.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After origin x s parked Dx Bx _ _ Gi).
- intros k I;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;apply K;now left.
Qed.
End Suffix.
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbm5 Qbxn QzT QbRb Qui QbmJ Qc0P Qbzk Qbzl Qc0Q Q97 Qb2 Qas Qjm Qb0 QZ QU QC5 Qyh QbQw Qc5 Qao QfB QbN QaG QbE QqO QaE Qos QQ QLb QP8 QzF QuO Qaz QX4 Qab QsB QeC QN Qds Qap QdS QUX QcN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhM1(origin s u a c:S)parked child parent previous:let builder:=BuilderKeyBuffer buf in let Good:=fun v:S=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yiw,u)=(None,a) ->evaluate(YoR,a)=(None,c) ->Good u ->Good c.
Proof.
intros builder Good BL LT Joint Ch M Name Fr Low Gap Parent Iu Buf Zero View Roll Account Gu.
destruct(YaC YE Yiw u)as(k&W).
destruct(Yf6L s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
injection View as Mem Dom Be.
refine(YhLy bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked a c parent Fr(YI _ _ _ _ Roll M) (proj1(proj1 Ia))Account _).
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhKk bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin u a child bound x y parked M Name Fc Ru(Yox s u child msg Mem Links)Roll Gu).
Qed.
Theorem YhM2(start head x s u v:S)parked child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkQ x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8N bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Yki \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s s parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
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
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yew u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRX s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGl;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygve start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
assert(Move:forall p,packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s u p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ intros q I;refine(YhKl bs pl rows n bo arr tx log buf address msg fence first lo Before After s s u q Dom Byte _ _ I).
- intros key InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite Mem. }
destruct Which as[->| ->].
- destruct(Ygvf s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
refine(YhLw s c v parked YBc parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
exact(YhM1 s s u a c parked child parent previous Before After Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero View Roll Account(Move parked Prior)).
- destruct(Ygvg head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhLw s c v parked YuW parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
refine(YhKi s u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked Mu Fr Above Ch Iu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu After _(Move parked Prior)Succ).
destruct(Move parent Current)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h r P R Reg b len d k Alloc;exact(Apart h r P R Reg b len d k(YhHi u s parent b len(eq_sym Mem)Alloc)).
Qed.
End Return.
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
Import extra.
Import alist.
Import Qbm5 QbxA QzT QbRb Qui Qc0R Qbzl Qc0Q QXd Qas QBm Qag QU Qck Qcu QsL Qyh Qmo QbQw Qao QaG QaE QK6 QQ QbRf QzF QuO QJ QN QBx QSd QcG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Frozen:=(fun origin v:S=>fun parked=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhM3(en s last origin:S)result parent prev kind parked:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcu.finish_body en Yeo s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (forall p v,(p=Yki \/p=YlU) ->evaluate(p,s)=(None,v) ->YxU v scratchStart(w2n prev)) -> (forall p v o,(p=Yki \/p=YlU) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Frozen origin v parked) ->Frozen origin last parked.
Proof.
intros BL LT M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxT _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Yki \/p=YlU) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yki;now split;[left|].
- exists YlU;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yno Yti ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
refine(YhLz bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked t last parent _(YI _ _ _ _ Prefix M)Fr Ev Release _).
exact(YhM0 bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked u t parent prev(YI _ _ _ _ Pick M)Gap(Range p u Which Arm)Run(Account p u None Which Arm(or_introl eq_refl))).
Qed.
Theorem YhM4(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop parked:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YsA x en child rec parent prev kind message rest ->YkQ x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg8N bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Frozen en en parent ->Frozen en en parked ->Frozen en z parked.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow Current Prior.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Y en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After en last z parked(eq_sym End)_).
refine(YhM3 en u last en result parent prev kind parked Before After Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhGW head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhM2 bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v parked child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm Current Prior).
Qed.
End Return.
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
Import lemmas.
Import QmC QcD Qjo Qhc Qyu Qb3 QbmS QbgJ QbOH QZ QT QoN QaS QN Qat Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Lemma YhM5 {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych x ws bs ->Ylc pl bs msg item ->Yr8 x y ws bs ->YFN x y bs tx msg fence first ->Ycb x y bs tx msg fence first -> (forall low,YaK low(globals x) ->YaK low(globals y)) ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->memaddrs y=memaddrs x ->be y=be x ->Ych y ws bs/\YbS y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Placed Loc Band Words Pass Mono Key Dom Byte.
split.
{ refine(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
intros;apply Band;lia. }
pose proof(YF5 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose(owns:=Ynn ws item bs pl rows n bo arr tx log builder fence first).
pose proof(Pass owns Rt)as Target.
refine(YQl y ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C)))Target).
destruct Target as(stop&os&fs&wm&Ptr&Align&Bound&_).
destruct C as((hp&H&Al&Lim&Base&Cache) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(YiZ x y hp stop ws item Cache Grow Key Dom Byte _).
pose proof Cache as(_& (_&Slot) &_&Earlier&Ready).
destruct Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
intros b len a Region Within.
destruct Region as[(-> & ->)|S].
- unfold YC in Within;apply Band;lia.
- destruct(Loc b len S)as[(Low&Hi)|Late].
+pose proof(Yt3 x hp item Ready b len S).
unfold YC in Within;apply Band;lia.
+exact(Words owns Rt b len(or_intror(or_intror S))Late a Within).
Qed.
End Qc0T.
Module Qc0U.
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
Import QLN Qbgh Qbj9 QnK QzT Q5m Qb3 Qui QbjC QbjD QFj Qas QZ QT QU Qcu Qvx Qaa Qao QaG QaE QQ QJ QaQ QN Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Rows:=fun(s:state 64 F)L=>YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem YhM6(s en mid:state 64 F)child message:mapped en ->YF en child ->YH child ->G en ->Live en ->returned_deposit s en mid child message ->exists x y rv hp len key,reached finish_body s(Yh guestFn_set_code)x/\ table_heap_frame en x hp(Yab hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\ Yn x(Yab hp(len+n2w 8)%w) /\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yy/\ Ycb en x bs tx msg fence first/\YfW en x tx msg/\YrU en x bs tx msg/\ YgkS en x child/\Yl x child 160=panSem.Word(n2w 0) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ (forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L).
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(Ygpu s en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZH en c x child _ _ Fr Fee Heap)as Step.
destruct(Ygpv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(Ygpp en x bs pl rows n bo arr tx log builder msg fence first _ _ Step(Yqf en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(Ygpq en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
assert(Bridge:(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L)).
{ split.
- intros L Start.
refine(YxE en x hp _ bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Start Step _ Before After).
intros k I;rewrite Gl,(proj1 Fee);destruct I as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros L End.
destruct Back as(MemG&Dom&Byte).
pose proof End as(prior& (rn&_&_&_&_& (p&old&fresh&warm&Ptr&Align&Lim&_) &_) &_).
assert(Globals:globals mid=globals y)by exact(f_equal snd MemG).
refine(YxE y mid p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L End _ ltac:(intros;now rewrite Globals)Before After).
constructor;[exact Ptr|unfold Yn;now rewrite Globals|exact Align|exact(conj(N.le_refl _)Lim)|now rewrite Globals|now rewrite Globals|exact Dom|exact Byte|].
intros;now rewrite(f_equal fst MemG:memory mid=memory y). }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step) (conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Bridge)))))))))))))))))).
Qed.
End Install.
End Qc0U.
Module Qc0V.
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
Import QgL Qbgh Qc0U QnK QzT QdA Q62 Qbj5 Qbjn QFj Qas QZ QT QU Qcu Qan Qvx Qao QaE Qcr QQ Qa9 Qai QJ Qab QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhM7(head s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:Prop:=let Rows:=fun(x:state 64 HostMemory.HostMemory)L=>YbL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in exists x y rv hp len key L,reached finish_body s(Yh guestFn_set_code)x/\ mapped x/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ YCG x child rec bs tx msg/\YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\ Yct bs tx msg fence first x key/\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\ Yb6 x Yc1 Yc0 YG/\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\Rows x L/\~Rows y L.
Theorem YhM8 input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YCG en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->Yal bs tx ->YcC bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->returned_deposit s en mid child message ->Yj en=Yj s -> (exists L,YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbL mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->YhM7 head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble Order Loc Msg Fr Rlo Gap Sp Low Ret Frame(L&Start&Lost).
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(YhM6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Front&Back).
assert(Sep:Yct bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yl x message 32=Yl en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yl;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YMY _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yci en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(Ygqp start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YCG x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygkb en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygkc en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
exists x,y,rv,hp,len,key,L;do 13(split;[assumption|]).
split;[apply Front;exact(YcX s en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Before After Frame Start)|].
intro End;exact(Lost(Back L End)).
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbjF QnK QzT QbjE QFj Qas QZ QT QIq QHR QU Qvx QaE QQ Qac QJ Qab Qaj QbMU QN Qau Qae.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Lemma YhM9(x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Rows x ->Rows y.
Proof.
intros Data D B Rx.
pose proof Rx as(prior& (rn&_&_&_&_& (p&old&fresh&warm&Ptr&Align&Lim&_) &_) &_).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
refine(YxE x y p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Rx _ ltac:(intros;now rewrite Gl)Before After).
constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)Lim)|now rewrite Gl|now rewrite Gl|exact D|exact B|].
intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.
Theorem YhMA(s t:state 64 F)key ret:mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Rows x ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->Rows x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->Step s t/\Rows t.
Proof.
intros M Gs Ls Rs Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\Rows y).
assert(Lift:forall x,mapped x ->Step s x ->Rows x ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|exact(YhM9 x y E D B Wx)].
exact(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(Ygq2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y2v s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\Rows y ->P(Yj y)).
{ intros(Sy&Wy).
pose proof(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St Wy). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzq s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(YyM s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Wx Eval).
- intros y E D B;split;[|exact(YhM9 s y E D B Rs)];exact(Ygq2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qc0W.
Module Qc0X.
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
Import Qbjf Qbjl Qbjc Qbji Qbjd Qc0W QbjF Qbkw QnK QzT QbjE QbNg QbNy Qas QZ QT Qbjj Qec QzJ Qvx QaE QQ Qa9 QJ Qaj QY QN QG Qay QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear:= (Yh guestFn_destroy_storage).
Theorem YhMB L input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Rows:=fun x:state 64 HostMemory.HostMemory=>YbL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in let Write:=fun x y=>Step x y/\Yl y tx 32=Yl x tx 32/\Rows y in mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->Rows s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->Step s t/\Rows t.
Proof.
intros D start G Live Step Rows Write Ms M Site Gs Ls Rs PL Before After Output Array Floor Order Body.
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(YgqV input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)Wy)). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(Ygq2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
exact(YhM9 bs pl rows n bo arr tx log buf msg fence first packet address Before After L x y E Dom B(proj2(proj2 W))). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
destruct(YgqY head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap K Run)as(S&Eq&_).
refine(Lift y(YI _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
pose proof Lx as(_& (_&_&_&_&_&_& (hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&_) &_) &_).
pose proof(w2n_lt hp)as Dim.
destruct Order as(Lo&Hi).
destruct(YjT x y(YD bs)v(proj1 Mx)K ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
exact(YD0 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Lo Gap After Gl Dom B Keep(proj2(proj2 W))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_&Rx).
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(S&Eq&_).
refine(Lift y(YI _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
exact(proj2(Yfx1 head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L Mx After Order Gx Rx K Run)).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&Rx).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as At.
pose proof(eq_trans Eq Sl)as Slot.
destruct(Ygqn start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Ms Gx Lx PL Before After Output Array Floor Slot T K At Run)as(S&Keep&_).
refine(Lift y(YI _ _ _ _ Run Mx)(Join x y W(conj S(conj Keep _)))).
pose proof Rx as(_& (_&_&_& (h0&outer&rws&_&_&Id& (_&Slot0&_) &_) &_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(proj2 Slot0)as S0;rewrite Slot in S0;injection S0 as Eq0;subst tab.
pose proof(proj2(proj1(proj2 Gx)))as Fields.
pose proof(Fields(Build_record_table 32 20 24 8)_ ltac:(cbn;auto 10)Slot)as High.
rewrite Id in T,High.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(builder:=BuilderKeyBuffer buf).
destruct(Ygql x key bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Mx Before After High T K(YerQ x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx))as(_&_&_&Ext).
exact(Ygsv QG.entry_call start x y key v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K Rx Ext).
- exact(Lift s M(conj(Ygpw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl Rs))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End Qc0X.
Module Qc0Y.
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
Import QjI QaC Qcw QgL QbVr Qbj8 QbjG QnK QFG QzT Qb8t Qbk3 QYk Qas Qb0 QZ QT QU Qan Qvx Qao QbE Qm2 QaE Qgo QQ Qa9 QbNc Qai Qcn QJ QaV QXD QY Qaxz QaQ QN Qat Qau QG QaT Qae QcN Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMC {F} L(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->Live origin ->G s ->YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->Ygpn origin s bs tx msg fence first key -> (forall a,YcM key 32 a ->YC key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YbL t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_) (_& (_&Fields) &_) (prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pf)Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YES _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Gap.
assert(Rows:YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(YfwM start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia))as Step.
assert(Query:forall hp r,Yn s hp ->Yq r=tab ->YaR s hp r ->YKg hp r key).
{ intros hp r H A Tr.
pose proof(Ygq4 s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
pose proof(proj2(Yf0u s tab key hp r(Yf0v s tab key K0)H A(proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite<-A;exact(Query hp r H A Tr)))as((next& (c&Post) &Bound) &_).
exists next;split;[exists c;exact Post|exact Bound].
Qed.
Theorem YhMD L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->YLD s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Yae s child ->Ybh s child msg ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Rows Reads PL Before After Output Array Floor Sponge Nibble Order Ready Addr Fr Rlo Gap St Buf Links Body.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct Ready as[Sep|Held].
- destruct Reads as(Cache&Idx&_).
pose proof(Yqf s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:Yem s bs tx key).
{ destruct Sep as[LowKey|H];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))LowKey)|now left]. }
destruct(Ygr s bs tx key Idx Mode)as(Kp&Kb).
exact(YgKA input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L D(reached_trans _ _ _ _ _ _ Sys Path)U P Body ltac:(lia)ltac:(lia)Before After key Kp Kb Addr Rows).
- destruct(YlY s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(YgrA input ctxt s0 k lower sys s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L key ret D Map Sys Path U P Rows Before After ltac:(lia)Tk Bk Addr Body ltac:(lia)).
Qed.
End Qc0Y.
Module Qc0Z.
Import Qaa Qan Qb8V.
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
Import Qcw QLN QbjO QbjP Qbj8 QbVb QnK QzT QbUR Qui QbgJ QFj Qas QT QU QlD Qv8 Qvx QaE Qcr QQ Qac QJ Qab QaQ QN Qat QJi Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YhME {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top L:let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 F=>YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W(prior& (rn&Facts) &Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,Yn s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(Ydf s hp p H P)in High;exact(W a Low High). }
destruct(YgJl s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After(fun _ _=>eq_refl)(fun _ _=>eq_refl)D B(fun p a P Low High _=>Keep p a P Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
- exists next;split;[exists count;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(YxE u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Lu _ _ Before After).
1:constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
intros k I;destruct I as[<-|[<-|[<-|[]]]];rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem YhMF L(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjj en/\ mapped en/\G en/\Live en/\YbL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcM hp 32 a ->YC hp 32 a) /\ Ygpn s en bs tx msg fence first hp/\YfW s en tx msg/\YrU s en bs tx msg/\ YkQ s en/\YFN s en bs tx msg fence first/\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M Gs Ls Rows Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(YgqF s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ymf _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L0 U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgI3 head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L0;apply Band;lia).
pose proof(YgqE s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(Ygpo s en bs pl rows n bo arr tx log builder msg fence first hp next(Yqf s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))) (Yqf en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
pose proof(YhME s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next L Before After H Align ltac:(lia)Gl D B Above Rows)as EnRows.
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj EnRows(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(Ygiz s en bs tx msg fence first hp H Above)(conj Updates End)))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YC.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydf s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qc0Z.
Module Qc0a.
Import Qan Qb8V.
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
Import Qcw Qc0Z QnK QzT QbjE QbjR QFj Qas QZ QT QU Qvx QaE Qcr QQ Qac QJ QaV Qab QY QN Qat Qau QJi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).
Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem YhMG(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->(forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->Rows t.
Proof.
intros M Gs Ls InitialRows Code Len Addr Scratch Low Run Time Publish Account.
destruct(YhMF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor L s t ptr len key st pad frontier ret M Gs Ls InitialRows Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&EntryRows&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(Ygq1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjj en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Rows x).
assert(Next:forall x y,I x ->Step x y/\Rows y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(Ygq0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)Y). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(Ygpw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- exact(YcX x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Before After E(proj2 Px)). }
assert(Pfin:I fin).
{ refine(YgqH en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial EntryRows)).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+refine(YxE x y p top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L(proj2 Px)Frame _ Before After).
intros name InK;apply Keys;destruct InK as[<-|[<-|[<-|[]]]];discriminate.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty(proj2 Px))).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty(proj2 Px))). }
destruct(Move fin t(YI _ _ _ _ Run M)Back Pfin)as((Eff&_) &Last);auto.
Qed.
End Rule.
End Qc0a.
Module Qc0b.
Import QcY Qd1 Qan.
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
Import QgL QbjJ QnK Qbj4 QzT QbjU Qbj5 QbjE Qc0Y Qc0a QbgI Qas QT QU Qan Qvx Qao Qm2 QaE Qcr QQ Qa9 Qac Qai QJ QaV QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YhMH L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Rows:=fun x:state 64 HostMemory.HostMemory=>YbL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->Rows s ->YCG s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YCG x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YCG x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(Ygpk s x child rec bs tx msg Fr Safe Replay Child). }
refine(YhMG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)L s t ptr len key st pad frontier ret lower M Gs Ls Initial Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros x y v tab desc hash Hit Mx((Gx&Lx&_) &Hash)Q T K V Slot Run _ Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygq7 start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(YhMC L start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Rx Hash Q Before After Slot T K V At Run)as Ry.
pose proof Ry as(next& (rn&State) &Bound).
assert(Ly:Live y)by(exists next;split;[exists rn,L;exact State|exact Bound]).
destruct(Ygpj start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YM8 x y Safe)(conj Regions(conj Records Replay))))).
- intros b x y v h Which Hit Mx Px Key Run Ty Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty Rx)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yci s x bs tx msg fence first key Pass K)]. }
split.
+exact(proj1(YgqK input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run)).
+exact(YhMD L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Rx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qc0b.
Module Qc0c.
Import QcY Qd1 Qan Qb8V.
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
Import QaC Qbja Qc0W QgL QnK Qbj4 QzT QbjY Qbj5 QbjE Qc0b QbgI Qas QZ QT QU Qan Qvx Qao Qm2 QaE Qcr QQ Qa9 Qai QJ QY Qaxz QN QG QaT Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMI {F} L(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=fun u:state 64 F=>YbL u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in mapped start ->G s ->Live s -> (YcG bs key \/Ycj s bs tx msg fence first key) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros G Live Ms Gs(prior& (rn&N&C&D&Tg&R&O&E&Cv) &Pf)Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0&_&fresh0&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YES _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot)as Gap.
destruct(YgqR start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia) (fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))as((last& (c&PostLive) &Bound) &_).
exists last;split;[exists c;exact PostLive|exact Bound].
Qed.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YhMJ L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Rows:=fun x:state 64 HostMemory.HostMemory=>YbL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->Rows s ->YCG s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached main sys(Yh guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->Rows x ->YCG x child rec bs tx msg ->evaluate(Yh guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(YhMH L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ce Ke Run _ Entry.
assert(Keep:forall x,Step en x ->YCG x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(Ygpk en x child rec bs tx msg Fr Safe Replay Ce). }
refine(YhMA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)L en fin key rv Me Ge Le Entry Ke Run _ _).
- intros x y v tab value Hit Mx Sx Rx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yci en x bs tx msg fence first key ToJournal(Yci s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
pose proof(YhMI L start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Rx Ready PL Before After Output Array Floor Slot T K V At Eval)as Ry.
destruct(YgqT start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V At Eval)as(Gy&Ly&Regions&Records).
destruct(Ygpj start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YM8 x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Rx Eval;pose proof Sx as(Gx&Lx&_).
exact(Destroy x y v(reached_trans _ _ _ _ _ _ Site Hit)Mx Gx Lx Rx(Keep x Sx)Eval).
Qed.
End Qc0c.
Module Qc0d.
Import QcY Qd1.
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
Import Qc0X QnK QzT Qc0c Qc0V QT Qcu Qan QaE QQ Qa9 Qai QJ QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMK input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> ~YhM7 head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Sys Path U P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order(x&y&rv&hp&len&key&L&At&Mx&Gx&Cx&Fr&Rlo&Gap&Ready&Code&Len&Addr&Scratch&Body&Rows&Lost).
pose proof Rows as(prior& (rn&State) &Bound).
assert(Lx:Live x)by(exists prior;split;[exists rn,L;exact State|exact Bound]).
apply Lost.
refine(YhMJ L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc1 Yc0 YG rv D Map Sys(reached_trans _ _ _ _ _ _ Path At)U P Time Gx Lx Rows Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body _).
intros a b v Site M Ga La Ra _ Run.
exact(YhMB L input ctxt s0 k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Map M(reached_trans _ _ _ _ _ _ Sys Site)Ga La Ra PL Before After Output Array Floor Order Run).
Qed.
End Qc0d.
Module Qc0e.
Import QcY Qd1.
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
Import QtN Qbgh QnK QzT Qbgc QbQu QdA Qui QXd Qbj5 QbgI Qas QZ QT Qcu Qan QaG QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qd3 Qc0V Qvx Qc0d.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhML input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->Yj en=Yj s ->G s ->Live s ->returned_deposit s en mid child message ->forall L,YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->YbL mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Frame Gs Ls Ret L Source.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YCG s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(Ygpk s en child rec bs tx msg Fc(YM8 s en(Ynr s en Frame)) (Yz0 s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcC bs tx msg fence first en child)by exact(YfA bs tx msg fence first s en child Frame Loc).
apply NNPP;intro Lost.
apply(YhMK input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YhM8 input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame(ex_intro _ L(conj Source Lost))).
Qed.
End Qc0e.
Module Qc0f.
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
Import Qbx7 QbxQ QbxS QbxR QZ QBm Qag QU QXw Qck Qcu QsL Qyh Qao QbA QaG QK6 QQ QuO QJ Qab QN QcG Qbxa Qbxb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbxo QbxQ Qbxm QbxS Qbxe QbxR Q9e Qbis QbOU Q97 Qas QZ QBm QU QC5 QXw Qmo Qao QaG QqO QQ QN Q8T Qbc6 QeC QX4 QzT QfB Qbxa QbxZ Qbj0 Qbbc Qc0Q Qc0P Qbzl Qbzk QbQw QaE.
Section Older.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(origin:S)(parked:word 64).
Local Abbreviation Good:=(fun t:S=>packet_live origin t parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhMM(en s last:S)result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcu.finish_body en Yeo s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (forall p x v o,Yj x=Yj s ->Ya x(strlit "child")child -> ((Yl s child 160<>panSem.Word(n2w 0) /\p=Yki) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAw)) ->reached Qcu.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good v) ->Good last.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGU Qcu.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as Live.
pose proof(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin v t parked Frame Live)as Lt.
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|exact Lt].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YhLz bs pl rows n bo arr tx log buf address msg fence first lo Before After origin parked t last parent _(YI _ _ _ _ Run M)Fr Ev Release Lt).
Qed.
Theorem YhMN(head u v:S)child parent previous o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YAw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Good u ->Good v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok Current Prior.
pose proof(Y9y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqu Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfyz head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAp u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
refine(YhLx origin c v parked parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After Mc Fr Low Gap Bc Ic Tail Ok _).
exact(YhKi origin u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked Mu Fr Above Ch Iu Cu Pu Logs Fu After Current Prior Succ).
Qed.
End Older.
End Qc0f.
Module Qc0g.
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
Import QcD Qjo Q34 Qhc Qfg QbSI Qbgc Q62 QXd QbOH QDp Qas QZ Qvx QbQw QmN Qaa Qao QfB QaG QeC QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhMO {F}(s mid:state 64 F)parent prev:YH parent ->YcF s parent prev -> (forall a,w2n prev+104<=w2n a ->memory mid a=memory s a) ->forall b len,YcH mid parent b len ->YcH s parent b len.
Proof.
intros(Floor&Roof&_) (tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Keep b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n prev+104<=w2n p ->w2n p+i<=w2n parent+280 ->Yl mid p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Keep.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
- left;refine(YCb s mid parent tab b len Tab _ _ T).
+apply(High parent 136);lia.
+intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite High in P by lia;rewrite L in P;injection P as<-.
rewrite High in Data,Cap by lia;right;exists l,z;auto 8.
Qed.
Lemma YhMP {F}(start s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb parent:let builder:=BuilderKeyBuffer buf in let Rows:=fun y L=>YbL y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in Layout s ->Packet s -> (exists ws item,Yaz s ws item/\Ych mid ws bs/\Ylc pl bs msg item/\ YbS mid ws item kb bs pl rows n bo arr tx log builder msg fence first) -> (forall b len,YcH mid parent b len ->YcH s parent b len) -> (forall L,Rows s L ->Rows mid L) ->Layout mid/\Packet mid.
Proof.
intros builder Rows Layout Packet(ws&item&L&Work&PW&Placed&Loc&C&Gap&Old)Live(w&q&Cache&P&_&New)Back Step.
destruct(live_cache_unique s ws item w q(proj1 C)Cache)as(-> & ->).
split.
- exists ws,item,L;exact(conj Work(conj PW(conj P(conj Loc(conj New(conj Gap(Step L Old))))))).
- destruct(YMQ s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)as(R&RR&Away).
refine(Y6d mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R(Step R RR)_).
intros r I b len c k A;exact(Away r I b len c k(Back b len A)).
Qed.
Lemma YhMQ {F}(start before s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb child rec parent prev message rest:let builder:=BuilderKeyBuffer buf in let Rows:=fun y L=>YbL y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->YgkG child a ->memory mid a=memory s a) ->Layout s ->Packet s -> (exists ws item,Yaz s ws item/\Ych mid ws bs/\Ylc pl bs msg item/\ YbS mid ws item kb bs pl rows n bo arr tx log builder msg fence first) -> ~(Layout mid/\Packet mid) ->exists L,Rows s L/\~Rows mid L.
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
refine(YhMP start s mid bs pl rows n bo arr tx log buf address msg fence first lo kb parent LayoutS Live Cache(YhMO s mid parent prev Fr Pk _)_).
- intros a H;apply High;[lia|apply YMY;[exact Fc|right;lia]].
- intros L At;apply NNPP;intro Bad;exact(None(ex_intro _ L(conj At Bad))).
Qed.
End Qc0g.
Module Qc0h.
Import QcY Qd1.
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
Import QtN Qbj2 Qbgi QnK QbsY Qbsc QzT Qbgc QbQu QdA Q62 QJD Qbgb Q9e Qbis QXd Qb2 Qas QZ QT Qcu Qan Qaa QaG QqO QaE QQ QLb QP8 Qa9 Qai QJ Qab QaS QsB QaQ QN Qds QG Qa3 Qd3 Qbxn Qao QsL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc0e Qbzk Qc0f Qbzl Qc0g QbQw.
Theorem YhMR input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->G s ->Live s ->let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow Gs Ls Frozen Current Prior.
destruct(Yh7X input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay& (sn&_&Frame&_&_&_&_&Ret) &LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YhML input ctxt s0 k lower sys head before s sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Frame Gs Ls Ret)as Rows.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMY child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqf mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5q mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRX mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YhMM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yew x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAp s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygjy s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygph s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yfz2 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Move:forall p,Frozen p s ->Frozen p x).
{ intros q LiveQ.
destruct(YMQ s s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LiveQ)as(L&Rq&Sep).
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x q Dom Byte _ _(YhKh s mid q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(Rows L Rq)Sep)).
- intros key InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX. }
refine(YhMN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked head x y child parent prev o cell dir floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok _(Move parked Prior)).
destruct(Move parent Current)as(prior&St0&Fl0&Apart).
exists prior;split;[exact St0|split;[exact Fl0|]].
intros h0 q P0 Rq Reg b len d j Alloc.
refine(Apart h0 q P0 Rq Reg b len d j(YhMO s x parent prev Fr Pk _ b len Alloc)).
intros a W;rewrite MemX;apply Hi;lia.
Qed.
End Qc0h.
Module Qc0i.
Import QcY Qd1.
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
Import QbsS QLN Qbgi QnK QzT Qbgc QdA Qui Q9e QXd QcI QZ QT Qcu Qan Qaa QaG QaE QQ Qa9 Qai QJ QN QG Qd3 Qad Qbxv Qbm5 QbRb Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc0h QbQw Qas.
Theorem YhMS input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkQ before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->G s ->Live s ->let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow Gs Ls Frozen Current Prior.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcC bs tx msg fence first s child).
{ refine(YghS bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhMR input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow Gs Ls Current Prior).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QnC Qbvn QbRv QmI QbRt QzT Qbfu QbkK Qui QXd Qas QmN QaG Qab QeC QN Qa3 Qsf Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qkf QaQ Qb3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhMT(start x en:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->Ye2 bs tx msg fence first x ->YsA x en child rec parent prev kind message rest ->YkQ x en ->Ycb x en bs tx msg fence first ->forall p pr,List.In(p,pr)((parent,prev)::rest) ->Y7 en bs tx msg fence first(YcH en p).
Proof.
intros(Head&_)Ready Target Hentry Pass.
destruct(Yog bs tx msg fence first x x eq_refl Ready)as(_&_&Fields&_).
pose proof(proj1 Target)as Ch.
destruct Target as(_&_&_&_&Floor&Gap&Above&Fp&_).
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros p pr I.
destruct(YhDz p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch Id)))))as((_&_&Logx) &_).
assert(Single:Ycx x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(Ygre x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ymd _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:YpH x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(Y4d x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
exact(Yd3 en bs tx msg fence first _ _ Back(Pass _ Own)).
Qed.
End Qc0j.
Module Qc0k.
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
Import Qbiv Qbgi QbsL QbsS Qbgc QbQu Q62 Qui Qbgb Q9e Qbis QXd Qas QZ Qaa QaG QbE QqO Qos QQ QLb QP8 Qcn Qab QaQ QN Qa3 QdS QbxQ QbxR Qbxc Qbxn Qao QsL Qbxa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc0R Qc0f Qc0P Qbzl QbmJ QbQw QaE QU QjD QuO Qbgh QJ Qcu.
Theorem YhMU(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked:mapped s ->Yl3 s parent prev ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7I head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Good:=fun v:S=>packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in(forall en mid,reached Qcu.finish_body s YcE en ->Yj en=Yj s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(YcE,en)=(None,mid) ->Ya en(strlit "msg")message -> ~returned_deposit s en mid child message ->Good mid) ->Good z.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
pose proof(YgkZ s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMY child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkb s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAX s en mid bs tx msg(Yz0 s en bs tx msg Frame)Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfj bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqf mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5q mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkc s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRX mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
intros Before After Good Prefix.
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YhMM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yew x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yl3 x parent prev).
{ apply(YAp s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ygvf mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
refine(YhLw s c y parked YBc parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Ok _).
refine(YhM1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s mid x a c parked child parent prev Before After Jm(proj1 St)Mx Name Fr Low Gap Pm Ix Bx Zero View Roll Account _).
refine(YhKl bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x parked(f_equal(@memaddrs _ _)X) (f_equal(@be _ _)X)_ _(Prefix en mid Path Frame K Ch Pre Ms NoDep)).
- intros key InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX.
Qed.
End Qc0k.
Module Qc0l.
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
Import Qbgf QbXH Qc06 Qbgg Qbgh Q34 QnK QzT QbWU Qas QZ QT QU QPW Q7N QDO QW4 QjD Qcu Qao QaG Qsy QaE QQ QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Import Qc07 QbXI QaC QbQw QmN QaQ.
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>Y7 v bs tx msg fence first(YcH origin parked).
Local Lemma journal_region:YS bs pl rows n bo arr tx log builder fence first log YP.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.
Theorem YhMV(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->Good s ->Own s ->Good t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(YgkN s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(YgkP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(YgkQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM6 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YgkO h u Mh Restore)as(e&w&E&W&T).
destruct(YgN1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkL u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOT u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
refine(YhLR origin u t parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Change _).
refine(proj1(YhLQ origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Mh ltac:(lia)Ord Low journal_region Before After E W T Pass _(YhLR origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior))).
intros b len A;exists(YcH origin parked);split;[|exact A].
exact(proj1(YgkX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O).
Qed.
Theorem YhMW(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcE en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcE,en)=(None,mid) ->Good en ->Own en ->returned_deposit s en mid child message \/Good mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgN3 en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgN1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_&_&_&_&Pass).
refine(proj1(YhLQ origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass _ La)).
intros b len I;exists(YcH origin parked);auto. }
destruct(YgkW _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhMV en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qc0l.
Module Qc0m.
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
Import Qbiv Qbgi QbsL QbsS Qbgc Qui Qbgb Q9e Qbis QXd Qas QaG QQ QP8 Qab QN Qa3 QbxQ QbxR Qbxc Qbxn Qao QsL Qbxa Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc0R Qc0f Qc0P Qbzl QbmJ QbQw QaE Qbgh QJ Qcu Qc0j Qc0k Qc0l QnK QzT QbsG Qbm5 Qbfu QbRt.
Lemma YhMX(start before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked r0:YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Ye2 bs tx msg fence first before ->YkQ before s ->Ycb before s bs tx msg fence first ->mapped s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yl3 s parent prev ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->evaluate(Qcu.finish_body,s)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) -> ~YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y2X s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->List.In(parked,r0)rest ->packet_live s z parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros(Sep&Bank&_)Ready Protection Pass M Gs Ls Fit Low Addr Room Parked Return Run Flow Fail Before After Tail I.
pose proof Return as(Chain&_&_&Fr&Lo&_&_&_&_&A&_).
destruct(Yh6r start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhMU before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked M Room Parked Return Flow _ Fail Before After _).
- exact(Yh7J head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
- intros en mid Path Frame K Ch Pre Ms No.
pose proof(YhMT start before s child rec parent prev(n2w 2)message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Sep Ready Return Protection Pass parked r0(or_intror I))as Own.
destruct Parked as(_&e&r&p&pr&tag&m& (_&_& (ew&Empty) &_) &_).
assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Frame).
assert(Ae:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
destruct(YhMW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parked s en mid child message ew(proj1 M)Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs) (YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)Fit Before After Low Addr Fr Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parked Frame(Tail parked r0(or_intror I))) (Ya4 s en bs tx msg fence first Frame _ Own))as[Bad|Ok];[contradiction|exact Ok].
Qed.
End Qc0m.
Module Qc0n.
Import QcY Qd1.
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
Import QLN Qbm5 QbsC Qbbo Qbju Qbsg QnK QzT Qbfu Qui QT Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Import Qbsh Qbxy Qcp Qa4 QaR QC0 Qc0K.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc0O Qc0A Qc0S Qa3 QbN QbRt QaJ QaG Qc0i Qc0m Qbgi.
Theorem finish_tail input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Yvm start post ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yar post=true ->YbH(dec_clock pre)post j ->forall e c older,YaH post e c older ->Y2X post older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh7c input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhLv start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
left.
destruct(Yh7b bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Yay _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YhLa start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
intros parked r I.
destruct(classic(kind=n2w 2))as[Is|Other].
{ subst kind.
destruct(classic(YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result))as[Normal|Fail].
2:{ exact(YhMX start pre en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked r Boundary Ready Protection Pass M Gen Le Fit Low Addr Room Entry Return Run Flow Fail Before After Tail I). }
pose proof(Ygqv bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
refine(YhMS input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass(proj1 Ready child(proj1(proj1 Return)))_ Entry Return Normal Room Pl Bo Flow Gen Le(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Return as(Chain&Link&_).
apply NNPP;intro Bad;apply(YgX0 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
refine(YhM4 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head pre en z child rec parent prev kind message rest result cell dir floor packet stop parked Boundary Return Protection Before After M Gen _ Other Pl Bo Run Flow(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Entry as(J&e&r1&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))].
Qed.
End Qc0n.
Module Qc0o.
Import QcY Qd1.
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
Import QLN Qbm5 QbsC Qbbo Qbju Qbsg QnK QzT Qbfu Qui QT Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Import Qbsh Qbxw Qbxy Qcp Qa4 QaR QC0 Q4y Qc0K.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMY input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Yvm start post ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yar post=true ->YbH(dec_clock pre)post j ->Ywj start post bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh7c input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhLp start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
destruct(Yh7b bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Ygqv bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
split;[exact Pass|].
pose proof(proj1(proj1(proj1(proj1 Entry))))as(h&_&_&_&H&_&Limit&_).
exists h.
refine(YhHw input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H Limit).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgX0 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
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
Import QkL QcI Qgz Qhw Qc5 QbN QaG QbE Qbd Qbu QN Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Definition YhMZ(s:S)parent(mark:word 64):Prop:=scratchStart<=w2n(Y8(memory s)parent 24) /\ w2n(Y8(memory s)parent 32)<=w2n(Y8(memory s)parent 40) /\ w2n(Y8(memory s)parent 24)+w2n(Y8(memory s)parent 40)<=w2n mark.
Lemma YhMa(start s y:S)parent prev tail ev rec:YbZ start s ->YU9 start y ->YaH s parent prev tail ->Yei s y parent prev ->YF y ev ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->Yae y ev -> (forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) -> (ev=parent/\rec=prev/\w2n old<=w2n top) \/ (exists kind msg,kind<>n2w 0/\Yjk y rec parent prev kind msg/\ let mark:=Y8(memory y)rec 56 in w2n old<=w2n mark<=w2n top/\YhMZ y parent mark)) ->YbZ start y.
Proof.
intros(c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_&_&_&old&Old&Buff) (p&b&others&root1&stack1&S1&N1&Sp1&L1&PB1) (E&R&Chain)Obs A Cur Pl Route.
unfold YF in Ec,A;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(proj1 S1)as(Ep&Rp&_);unfold YF in Ep;rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(YqG _ _ _ _ _ N)as(Links&_).
pose proof(Yqs s y parent prev _ _ Chain Links Obs)as Sy.
exists ev,rec,others,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1(conj Pl _)))))).
destruct Pl as(top&Top&_);exists top;split;[exact Top|].
destruct(Route old top Old Top)as[(-> & -> &Mono)|(kind&msg&NZ&Link& (Lo&Hi) &Base&Len&Room)].
- pose proof(Ymx _ _ _ _ Sp1 _ Sy)as Same;rewrite Same.
exact(YfzI s y root stack parent prev tail old top N Obs Mono Buff).
- pose proof(spill_child y ev rec parent prev kind msg _ NZ Link Sy)as Pushed.
pose proof(Ymx _ _ _ _ Sp1 _ Pushed)as Same;rewrite Same.
pose proof(YfzI s y root stack parent prev tail old(Y8(memory y)rec 56)N Obs Lo Buff)as Prior.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;repeat split;assumption.
Qed.
End Qc0p.
Module Qc0q.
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
Import QbdV Qcx QjP QZ Q6Y Qpl QU Qsu QlD Qao QtG QbdU QaO QaM QJ Qab Qaj Qa5 QN Qk4 Qn8.
Open Scope N_scope.
Definition YhMb:=match Ygbv with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma YhMc:Ygbv=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]YhMb.
Proof. reflexivity. Qed.
Theorem YhMd {F}(s t:state 64 F)ev empty keys:prefix_target child_msg_mark keys(snd YyG)=Some child_msg_site -> (forall key,List.In key keys ->framed key YF6=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybl s child_msg_site v/\ evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCd keys s v/\globals v=globals s/\ Yl v ev 216=panSem.Word(n2w 0) /\ (forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(Ygbw s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Zero&Foot).
destruct(Yhc _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfM _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yi)by(rewrite(YlT _ _ _ _ At);exact C).
pose proof(Ygp _(@Yd3e F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yl;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp fp Sp Fp.
rewrite capture_child_scratch in Path.
destruct(YWJ _ _ _ _ _ _ _ _ Path eq_refl)as(arg&_&Next).
destruct(Yb5X child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []Ygbv eq_refl Next)as(pc&ls&rt&val&mid& (vs&A&L&_) &B&Rest).
injection A as<-.
set(st:=set_var(strlit "call_data")arg u)in*.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hsp:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))by(unfold st;cbn[set_var set_locals globals];now rewrite G).
pose proof(YaMd _ _ _ _ _ _ _ _ _ Fn Hsp L B)as Go.
rewrite YhMc in Rest.
destruct(Yb5X child_msg_mark _ _ _(strlit "child_mem_mark")One(strlit "frame_mem_mark") []YhMb eq_refl Rest)as(pc2&ls2&rt2&val2&mid2& (vs2&A2&L2&_) &B2&Rest2).
injection A2 as<-.
set(st2:=set_var(strlit "child_mark")val(set_locals(locals st)mid))in*.
assert(Fn2:FLOOKUP(code st2)(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(unfold st2;cbn[set_var set_locals code];rewrite(proj1(proj2 Go));unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st2)(strlit "frame_mem_ptr")=Some(ValWord fp))by(unfold st2;cbn[set_var set_locals globals];rewrite(proj1 Go);unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(YaMd _ _ _ _ _ _ _ _ _ Fn2 Hs L2 B2)as(_&_& ->).
assert(Test:spine_keeps(strlit "child_mem_mark")child_msg_mark YhMb=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(Yeja _ _ _ _ _ _ Rest2 Test);apply YfQA.
Qed.
End Qc0q.
Module Qc0r.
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
Import Qc0q QJL Qu7 Qk9 Qql QZ Ql3 QJI QU Qaa QtG QHo QaM QcU Qax QsO Qbm Qqp Qjr QJ Qab Qa5 QN Qk4 Qba QeA Qn2 Qa6.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition YhMe:=strlit "out_start"::strlit "caller"::strlit "to"::YdDU.
Theorem YhMf {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybl s QtG.child_msg_site v/\ evaluate(QtG.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCd YhMe s v/\globals v=globals s/\ Yl v ev 216=panSem.Word(n2w 0) /\ (forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YhMd;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem YhMg {F}(s t:state 64 F)ev rec tail empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->YjY ev rec tail ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybl s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yl site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mem_mark")fp/\ YCd[strlit "out_start";strlit "out_size"]s site/\ Yl site ev 32=Yl s ev 32/\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymv s ->YiQ site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YhMf s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Zero&Mark&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold QtG.child_msg_site,Ybl in Bind,Here;rewrite YapW in Bind,Here.
destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YKJ(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3j(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YSt(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yl v ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Frame;intros i In Eq;apply Qa6.YdC in Eq; [cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YX6(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbJ _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yl endc ev 216=panSem.Word(n2w 0));unfold Yl;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply(Mark sp);now rewrite<-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold YhMe,YdDU;cbn;auto 10. }
split.
{ change(Yl endc ev 32=Yl s ev 32);unfold Yl;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgLl v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YhMe;cbn;auto);assumption. }
intro Q;change(YiQ endc m);eapply YdDd;[exact Cv|exact(YdDc s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yo in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qc0r.
Module Qc0s.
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
Import QdF QlV QCl Qhh QT QU Qzs Qao Qam QaY QaM MessageFields QsO QxG Qaf QzQ QJ Qab Qaj QN Qa1 QmO QaA QcG.
Open Scope N_scope.
Lemma YhMh {F} root(start s t:state 64 F)m ret:code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists entry pushed value,reached root start(Yh guestFn_start_child)entry/\ evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\ Yj t=Yj pushed/\Yj entry=Yj s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\ YiW entry YfT/\YCd[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(Yrk _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(YdA _ _ _ _ _(Ynh(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6k s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdDg,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[<-|[]]]]];symmetry;assumption.
Qed.
Local Opaque evaluate.
Theorem YhMi {F} root(start s t:state 64 F)msg ret:reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->YiW s YfT ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start Yfi u/\evaluate(Yfi,u)=(Some(panSem.Return ret),last) /\ Yx u=Yx s/\Yx t=Yx last/\ Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\YiW u(strlit "csnap"::YfT) /\YCd[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(YgM,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[YgM Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(YdA YgM _ u last ret(fun a b x Bad=>YiD YgM eq_refl a b _ Bad)Body)as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcRI g q _ _ _ eq_refl Guard)as Pass end.
destruct(YOa _ _ _ _ _ _ _ Guard)as(_&Tail).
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
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfT List.map List.In]in In;intuition discriminate|exact Val].
Qed.
Theorem YhMj {F} root(start s t:state 64 F)m ret:code start=Yi ->Ya s(strlit "cm")m ->reached root start QsO.launch_tail s ->evaluate(QsO.launch_tail,s)=(Some(panSem.Return ret),t) ->exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yx en=Yx s/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\ reached root start Ynz ready/\Yj ready=Yj opened/\YiW ready(strlit "csnap"::YfT) /\ evaluate(Ynz,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\YCd[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YJ _ _ C0 _ _ Site)as C;destruct(YhMh root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&Slots).
destruct(YhMi root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars&Kept).
assert(Cc:code caller=Yi)by(exact(YJ _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y53)Ynz,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y53)Ynz)caller)in At.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y53 p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y53 extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,YaeG in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yx caller=Yx s);exact(eq_trans Data(f_equal(@Yx _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yx _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.
Local Opaque evaluate Yi.
  End Qc0s.
Module Qc0t.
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
Import QT QU Qao QaY QaM MessageFields QsO QJ Qab QN QmO.
Open Scope N_scope.
Import QBF QGG QFC QG Qgz Qhw QZ.
Lemma YhMk {F}(start site ready entry final t:state 64 F)child rec:code start=Yi ->reached QG.entry_call start QsO.launch_tail site ->clock t<=clock site ->YCd[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]site ready -> (forall m,Ya ready(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) -> (forall m,Ya ready(strlit "child_mem_mark")m ->Yl entry rec 56=panSem.Word m) ->w2n rec+104<=w2n child ->Yei entry final child rec ->memory t=memory final ->YbMO start t rec.
Proof.
intros M R Time Slots Saved SavedFp Gap Watch End.
assert(Site:reached QG.entry_call start(discard "start_child" launch_args)site)by(eapply reached_child;[exact R|apply seq_left_run]).
destruct(Yb6s start _ _ M Site)as(mode&Checked&Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(Yb6t _ _ Checked)as(-> &_).
destruct Seen as(old&sp&fp&_&_&_&_&W&V).
exists sp,fp;split.
- unfold Yl;rewrite End,Watch by(exact(Y7i child rec rec 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply Saved;unfold Ya;rewrite Slots by(now left);exact W.
- split.
+unfold Yl;rewrite End,Watch by(exact(Y7i child rec rec 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply SavedFp;unfold Ya;rewrite Slots by(now right;left);exact V.
+exists(discard "start_child" launch_args),site,launch_args.
exact(conj Site(conj(conj eq_refl eq_refl)(conj Time(conj W V)))).
Qed.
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
Import QYz QbwI QZ QT QU Qc5 Qaa QbK Qao QfB QaG Q29 QbJ QQ QbE4 QwD QbBu QJ QaS Qm4 Qk6 QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhMl(s:S)child rec:=YcF s child rec/\YhEx s child rec/\ (forall a,Yev s child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n child)).
Theorem YhMm input ctxt s0 k(op opened entry:S)parent kind msg child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->YZ op ->empty_word op ->YF op parent ->Yq6 op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->mapped entry ->globals entry=globals opened ->(forall a,~YKi rec a ->memory entry a=memory opened a) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YhMl entry child rec.
Proof.
intros D start Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap.
pose proof(YH2 op opened _ Mo Arena Open Logic.I)as After.
pose proof(YI _ _ _ _ Open Mo)as Mz.
pose proof(YtR _ _ _ _(strlit "evm_empty")Empty Open)as Em.
rewrite G in R.
destruct(Yf8W input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)as(c&r& [= <-] &Cr&_&Full).
rewrite R in Cr;injection Cr as<-.
destruct(YfRN input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)as(c&r& [= <-] &Cr&Where).
rewrite R in Cr;injection Cr as<-.
destruct(Yf8s op opened parent kind msg(ValWord child)Mo Empty Act Cur Kind Msg Open)as(c&r&l& [= <-] &Cr&Slot&Pl).
rewrite R in Cr;injection Cr as<-.
destruct Fr as(_&Top&_).
specialize(Full ltac:(lia)).
change scratchEnd with 2965299200 in Top.
assert(Above:forall a,w2n rec+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yo in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,i<=232 ->Yl entry child i=Yl opened child i).
{ intros i I;apply Above;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Same:forall a,Yev opened child a ->memory entry a=memory opened a).
{ intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[apply Fields;lia|apply Fields;lia|now apply Above]. }
split.
- apply(Yop opened entry child rec Full(YBf opened entry Mz Men));[intros low L;unfold YaK;rewrite G;exact L|exact Same].
- split.
+exists l;split;[|rewrite Fields by lia;exact Slot].
intros b cap B C;rewrite Fields in B,C by lia;exact(Pl b cap B C).
+intros a A;exact(Where a(Y8z opened entry child rec a Full Same A)).
Qed.
End Qc0u.
Module Qc0v.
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
Import Qc0u QbWa QbWc Qbg7 Qbg6 QbWe QbWb QZ QT Qag QU Qck Qc5 Qaa QbK Qao QbE6 Qje QaG QbJ QQ QwD Qac Qai Qjz QdC Qjr QJ Qab Qm4 QN QG QwY Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YhMn input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp child cr out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->YZ op ->YF op parent ->Yq6 op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->(forall a,~YKi cr a ->memory entry a=memory opened a) ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->w2n cr+104<=w2n child ->scratchStart<=w2n cr ->Yl entry child 112=panSem.Word msg ->(YiQ entry msg \/YzG entry child cr msg) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock final ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YhMl entry child cr ->~YIG final.
Proof.
intros D start Mtop Reach Mo Arena Act Cur K M Fp Sp Open Gentry Keep Re Ev' Cur' Fr Gap Bottom Ptr Mode U P Time Body(Pkc&_&Wc).
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
assert(Emp:empty_word entry)by exact(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Re(or_introl eq_refl)).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yo;lia).
assert(ScrE:forall a,Yev entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,Yev entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct Mode as[Quiet|Mode].
{ destruct Arena as(hp&f&sp0& (_&Fe&Se) &_&_&Low&Fit&Top&_).
rewrite Fp in Fe;injection Fe as<-;rewrite Sp in Se;injection Se as<-.
destruct(YfRZ op opened parent kind msg fp sp(ValWord child)Mo Act Cur K M Fp Sp Low Fit Top Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite<-Gentry,Cur' in Cur3;injection Cur3 as<-.
refine(YgLg input ctxt s0 k entry final child cr out(cr+n2w 103)%w msg D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Quiet Body _ _).
- apply(Yuy opened entry child _ Fr Fo).
intros cell Later;apply Keep;intros(off&Offs& ->).
rewrite !Yo in Later by lia;lia.
- rewrite Yo by lia;lia. }
assert(MoveC:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall a,Yev entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxF en a).
{ intros en R Eq a Own.
apply(Y2n input ctxt s0 k lower entry en cr child msg D U P Re ltac:(rewrite Body;exact Time)Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:YgLb final child).
{ refine(YgLi input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body Frc _).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfRa input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body)as(_&Ocf&_).
assert(ActF:YF final child).
{ unfold YF;rewrite<-Ev';exact(Yap _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YgLc final child ActF Starter(fun a A=>ScrE a(Ocf a A))).
Qed.
End Qc0v.
Module Qc0w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ Qag Qck Qao Qam QU1 QbBq QaU Qbn Ql2 QfZ QQa Q9d QdC QZE Qjr Qaf QJ QbD Qaj Qdu QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhMo ev a:=YeR7 ev a \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Theorem YhMp input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yk8 mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhMo ev a ->evaluate(Yk8,mid)=(r,last) ->YaZ r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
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
split.
*pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ynj(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*transitivity(memory s a);[|exact(proj2 H)].
destruct Outside as[Out|[->| ->]].
-- exact(YfG3 input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Out(Y33 a Floor)Body Good).
-- exact(YfGR input ctxt initial k p s args ls rt ev 88 rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_introl eq_refl)Body Good).
-- exact(YfGR input ctxt initial k p s args ls rt ev 136 rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_intror eq_refl)Body Good). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
Theorem YhMq input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhMo ev a ->Yl en ev 112=panSem.Word msg ->YiQ en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8X en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YYN en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YvA Yk8)(YD9 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yk8 mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YhMp input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qc0w.
Module Qc0x.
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
Import QOz Qc0w QZ QT Qag Qa2 Qf6 QdZ Qhy Qck Qaa QbK Qao QfB QaG Q29 QbJ QaU QQ QwD Qac QVs QbBT QdC QbBu QbAf Qjr Qaf QJ Qab Qaj QaS QY QN QG QbAj Qk2 QAb QfN Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Yns)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YhMr input ctxt s0 k p z rr ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcF p ev rec -> (forall a,Yev p ev a ->scratchStart<=w2n a) -> (forall a,Yev p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yl p ev 112=panSem.Word msg ->YiQ p msg ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YfGd p ev rec z.
Proof.
intros D start M Root Act Fr Pk Scr Out Ptr Quiet Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply(q_step p p z ev rec(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl))))Mp(YI _ _ _ _ Run Mp)).
- intros low Init.
refine(YfEG p z(fun u=>YaK low(globals u))0 rr(proj1 Mp)Run Flow(N.le_0_l _)_ Init _).
+intros u t E;rewrite(f_equal snd E:globals t=globals u);auto.
+intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ L.
exact(Y0c u t f args body ls rt r low(YJ _ _(proj1 Mp)_ _ At)(Y50 f Wr)Enter L Ex Fl).
- intros a A.
refine(YhMq input ctxt s0 k p ev msg a rr z D Root Act Fr _ _ Ptr Quiet Run Flow).
+destruct A as[O|[->| ->]];[exact(Scr a O)|rewrite Off by lia;lia|rewrite Off by lia;lia].
+destruct A as[O|[->| ->]].
*destruct(Out a O)as[H|[H|H]];[right;now left|right;now right|left;now left].
*left;right;exists 8;split;[right;left;reflexivity|reflexivity].
*left;right;exists 232;split;[right;right;right;reflexivity|reflexivity].
Qed.
Theorem YhMs input ctxt s0 k s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcF s ev rec -> (forall a,Yev s ev a ->scratchStart<=w2n a) -> (forall a,Yev s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yl s ev 112=panSem.Word msg ->YiQ s msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YcF t ev rec/\(forall a,Yev t ev a ->Yev s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YVt _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfGe s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Ye9 ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YoY st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YME st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YLn _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Ye9 ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
destruct(YhMr input ctxt s0 k en z rr ev rec msg D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))ltac:(change(Yl(Yj en)ev 112=panSem.Word msg);rewrite Entry;exact Ptr)ltac:(change(YiQ(Yj en)msg);rewrite Entry;exact Quiet)B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yn z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Ye9 ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,Yev z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(Yf8u z ev rec hp a(Yfh z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(Yop z t ev rec Pz(YBf z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y8z z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qc0x.
Module Qc0y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Ql7 Qc0u Qc0x Qbg7 Qbg6 QZ QT Qav Qaa QbK Qao QbE6 QfB QaG QmR QQ Qd2 QwD Qai Qjr QJ QN Qo6 QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap_k:excludes_site YEi neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\Yq8(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhMt input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->(YiQ s msg \/YzG s ev rec msg) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YhMl s ev rec ->YhMl t ev rec.
Proof.
intros D start M Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run(Pk& (l&Pl&Slot) &Where).
assert(Range:forall a,Yev s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->w2n rec<=w2n a).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
intros a A;destruct A as[O|[->| ->]].
- destruct(Where a O)as[->|[->|(Lo&_)]];[| |lia];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Scr:forall a,Yev s ev a ->scratchStart<=w2n a)by(intros a A;exact(N.le_trans _ _ _ Rlow(Range a(or_introl A)))).
assert(Out:forall a,Yev s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a).
{ intros a A;destruct(Where a A)as[L|[L|(_&L)]];auto. }
assert(Result:YcF t ev rec/\(forall a,Yev t ev a ->Yev s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w).
{ destruct Mode as[Quiet|Paid].
- exact(YhMs input ctxt s0 k s t ev rec ret msg D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run).
- refine(YfRa input ctxt s0 k s t ev rec ret D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out _ Run).
intros en R SF a A.
exact(Y2n input ctxt s0 k lower s en rec ev msg D U Pairs Rs ltac:(rewrite Run;exact Time)E Fr Ptr Rlow Paid R SF a(Range a A)). }
destruct Result as(Full&Sub&K8&K232&K88).
split;[exact Full|split;[|intros a A;exact(Where a(Sub a A))]].
exists l;split.
- intros base cap B C;apply Pl;unfold Yl in*;[rewrite<-K8;exact B|rewrite<-K232;exact C].
- unfold Yl in*;rewrite K88;exact Slot.
Qed.
End Qc0y.
Module Qc0z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbem QbtY Qbg6 QZ QT QiS QbK Qao QaG Qn3 QbJ QQ QbM Qac Qai Qm3 QJ Qab QN QG Qa3 Qk2 Qjr QbF2 Qbdm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbtZ Qk2 QRv QkZ QcQ Qo6 Ql7 Qav QmR Qd2 Qka QR9 QbJ QtN Qcn Qej.
Local Example child_start_cap_k:excludes_site YEi neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\Yq8(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhMu input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->(YiQ s msg \/YzG s ev rec msg) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yg8 s ev ->Yvi s ev rec ->Ya7 t ev rec/\Yvi t ev rec.
Proof.
intros D start MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run Placed Bank.
pose proof(path_mapped _ _ _ _ MappedStart Rs)as M.
assert(Both:YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yf9X s t ev).
{ destruct Mode as[Quiet|Paid].
- destruct(Ygcj input ctxt s0 k s t ev rec msg ret D Rs E Cur Fr Rlow Gap Ptr Quiet Run)as(Act&Cont&_).
split;[exact Act|split;[exact Cont|]].
intros a O.
exact(proj2(Y2R s t ev rec a ret M Empty E Cur Fr Gap(proj1(Yetk ev rec a Fr Gap O)) (YfXO input ctxt s0 k D s ev rec msg Rs E Cur Fr Rlow Gap Ptr Quiet a(or_introl O))Run)).
- destruct(Yh9a input ctxt s0 k lower s t ev rec ret msg D MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Paid U Pairs Time Run)as(Act&Cont&_&Keep).
split;[exact Act|split;[exact Cont|]].
intros a O.
destruct(Yetk ev rec a Fr Gap O)as(Away&Low).
refine(Keep a ltac:(lia) (or_intror Low)_ Away).
destruct O as(i&I& ->);left;right;exists i;split;[cbn[List.In]in I;intuition congruence|reflexivity]. }
destruct Both as(Et&Ct&Fields).
pose proof Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&_).
destruct Bank as(b&n&old&B&Cap&Old&Bound&Side);rewrite Top in Old;injection Old as<-.
destruct child_start_cap_k as(Ex&Live&CapSafe).
assert(Init:Yeq(w2n rec)(globals s))by(exists fp,top;auto).
destruct(Y08 _ s t _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)YZK=Some(ValWord f))in Fptr;rewrite(Yb6f(Yh guestFn_frame_start)s t _(proj1 M)eq_refl Run)in Fptr;unfold YZK in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
assert(Next:Ya7 t ev rec).
{ split;[exact Et|split;[exact Ct|]].
split;[exact(YtR _ s t _ _ Empty Run)|].
apply(Yf9U s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:Yvi t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }
exact(conj Next NewBank).
Qed.
End Qc0z.
Module Qc10.
Import Qc0v QbWa QbWf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbem QbtY Qbg7 Qbg6 QZ QT QiS Qaa QbK Qao QaG Qn3 QbJ QQ QbM Qac Qai Qm3 QJ Qab QN QG Qa3 Qjr QbF2 Qbdm Qc0u Qc0y QbwI QfB QbBu Q29.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qka QbJ QtN Qcn.
Import HostMemory.
Import ListNotations.
Import Qc0z Qp2 Qk6 Qm4 Qc5 QU Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhMv(s:S)child rec:=Ya7 s child rec/\Yvi s child rec/\ (forall t:S,mapped t ->Yx t=Yx s ->YhMl t child rec/\~YIG t).
Lemma YhMw(s:S)child rec:mapped s ->YhMv s child rec ->YcF s child rec/\YhEx s child rec.
Proof.
intros M(_&_&Next).
destruct(Next s M eq_refl)as((Pk&Place&_) &_);exact(conj Pk Place).
Qed.
Lemma YhMx(s t:S)child rec:Yx t=Yx s ->YhMv s child rec ->YhMv t child rec.
Proof.
intros G(St&B&More).
split;[exact(YiI s t child rec G St)|split;[exact(YdfK s t child rec G B)|]].
intros y Y E;exact(More y Y(eq_trans E G)).
Qed.
Theorem YhMy input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp len child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->YZ op ->empty_word op ->YF op parent ->Yq6 op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl op msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->(forall a,~YKi rec a ->memory entry a=memory opened a) ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->Yl entry child 112=panSem.Word msg ->(YiQ entry msg \/YzG entry child rec msg) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock final ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return ret),final) ->YhMv final child rec.
Proof.
intros D start M Reach Mo Arena Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open G Keep Hit E R Fr Ptr Mode U P Time Run.
pose proof(YH2 op opened _ Mo Arena Open Logic.I)as After.
destruct(YVO op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open After)as(c&r& [= <-] &_&C&Low&Gap&Placed&_).
rewrite<-G,R in C;injection C as<-.
destruct(YdfL op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open)as(c&r& [= <-] &C&Bank).
rewrite<-G,R in C;injection C as<-.
assert(Fields:forall i,List.In i[8;16;232] ->Yl entry child i=Yl opened child i).
{ intros i I;apply Keep;intros(j&Small&Eq).
pose proof(proj2(Yetk child rec _ Fr Gap(ex_intro _ i(conj I eq_refl))))as H.
rewrite Eq,Yo in H by(pose proof(w2n_lt child);lia);lia. }
pose proof(path_mapped _ _ _ _ M Hit)as Men.
pose proof(YhMm input ctxt s0 k op opened entry parent kind msg child rec D Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap)as Seed.
pose proof(YhMt input ctxt s0 k lower entry final child rec ret msg D M Hit(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))E R Fr Gap Low Ptr Mode U P Time Run Seed)as(Pk& (l&Pl&Slot) &Loc).
enough(Both:Ya7 final child rec/\Yvi final child rec).
{ split;[exact(proj1 Both)|split;[exact(proj2 Both)|]].
intros t Mt Eq.
split.
2:{ intro Loss.
exact(YhMn input ctxt s0 k lower op opened entry final parent kind msg fp sp child rec ret D M Reach Mo Arena Act Cur Kind Msg Fp Sp Open G Keep Hit E R Fr Gap Low Ptr Mode U P Time Run Seed(YgLp t final Eq Loss)). }
pose proof(f_equal fst Eq:memory t=memory final)as Mem.
split.
- apply(Yop final t child rec Pk(YBf final t(YI _ _ _ _ Run Men)Mt)).
+intros low Al;rewrite(f_equal snd Eq:globals t=globals final);exact Al.
+intros a _;now rewrite Mem.
- split.
+exists l;split;[|unfold Yl;rewrite Mem;exact Slot].
intros b cap B C;unfold Yl in B,C;rewrite Mem in B,C;exact(Pl b cap B C).
+intros a A;exact(Loc a(Y8z final t child rec a Pk ltac:(intros;now rewrite Mem)A)). }
refine(YhMu input ctxt s0 k lower entry final child rec ret msg D M Hit(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))E R Fr Gap Low Ptr Mode U P Time Run _ _).
- destruct Placed as(b&h&n&f&top&W).
exists b,h,n,f,top;rewrite !Fields by(cbn;tauto);now rewrite G.
- destruct Bank as(b&n&top&W).
exists b,n,top;rewrite !Fields by(cbn;tauto);now rewrite G.
Qed.
End Qc10.
Module Qc11.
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
Import Qbdm Qc0r Qc0s QJm Qbg4 Qbg7 Qbg6 QZ QT Ql3 Qa2 QU Qgz Qhw QbW Qaa QbK Qao Qje Qbj QaG Q29 Quc QQ QbM Qjv QgM Qxz Qp2 Qac Qai Qbm Qqp Qjr QJ Qab Qaj Qbu QGX Qk6 QY QN QG QwY Qk4 Qae QUa Qar Qc0t QFC Qc10 Qah Qcl Qju Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhMz input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->(Ymv s \/YBk s) ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YbMO(set_clock k s0)t r/\ (forall c,YF t c ->YhMv t c r) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory t)r 56)).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjY ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhMg s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhMj Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7T en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YdAB Ybl s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&SavedFp&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5A en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVs en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygcd en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Observed:(YiQ entry msg \/YzG entry child cr msg) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yei entry final child cr).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiQ entry msg).
{ exact(YdDR site entry msg(w2n msg)Room(N.le_refl _)(YBf site entry Msite Men)HighCell(Qt Quiet)). }
destruct(Ygcj input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_&CurF&Watch&_).
exact(conj(or_introl Q)(conj CurF Watch)).
- assert(Q:YzG entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(YgiL s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfRZ en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YgiP input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_&CurF&Watch&_).
exact(conj(or_intror Q)(conj CurF Watch)). }
destruct Observed as(Mode&CurF&Watch).
assert(SavedCell:Yl entry cr 56=panSem.Word fp).
{ apply SavedFp;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
intros r Rr;rewrite(f_equal snd Final:globals t=globals final),CurF in Rr;injection Rr as<-.
split.
{ refine(YhMk(set_clock k s0)site ready entry final t child cr(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Root R)_ Slots Saved SavedFp Gap Watch(f_equal fst Final)).
pose proof(Ya8 _ _ _ _ _ _ _ _ R Run Launch).
pose proof(evaluate_clock _ _ _ _ Launch);lia. }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
assert(Same:forall a,~Qm4.YKi cr a ->memory entry a=memory opened a).
{ intros a A;rewrite Keep by exact A;now rewrite(f_equal memory AF:memory ready=memory opened). }
pose proof(YhMy input ctxt s0 k lower en opened entry final ev(n2w 1)msg fp msg _ child cr out D Init(reached_trans _ _ _ _ _ _ Root LocalOpen)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Gentry Same(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr Mode U Pairs ltac:(lia)Body)as St.
pose proof(YhMx final t child cr Final St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as ActiveEnd;unfold YF in A,ActiveEnd;rewrite ActiveEnd in A;now injection A as<-. }
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(theWord(Yl t cr 56)))).
unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y7i child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yl in SavedCell;rewrite SavedCell;exact Fp.
Qed.
End Qc11.
Module Qc12.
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
Import Qc0p Qbwh Qc11 QbwO Qbg4 QbW Qaa Qao QbE QQ Qai Qqp QJ Qbu QN QG Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhN0 input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->(Ymv s \/YBk s) ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yae s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory t)r 56)) /\ YhMZ t ev(Y8(memory t)r 56).
Proof.
intros D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run(fp&Ptr&Base&Len&Fit)r Cur.
pose proof(proj2(proj2(YhMz input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run r Cur)))as Mark.
split;[exact Mark|];rewrite Mark in Ptr;injection Ptr as<-.
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ destruct Mode as[Quiet|Rows].
- exact(YhFD input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap Stack Quiet Run).
- exact(YhFi input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U Pairs Time Run). }
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory s)ev i).
{ intros i Bound;unfold Y8;f_equal;apply Keep;[rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia. }
unfold YhMZ;rewrite !Fields by lia;auto.
Qed.
End Qc12.
Module Qc13.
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
Import QiP Ql7 Qy3 Qav QaF Q5T Qvw QaJ Qaf Qaq QJ QN Qk4 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate.
Definition YhN1(p:prog 64):bool:=match p with|Dec k _ _ _=>bool_decide(k=strlit "empty") |DecCall k _ _ _ _=>bool_decide(k=strlit "child_mark") |_=>false end.
Example cursor_excluded:forallb(YaF YhN1 YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Reach.
Context {F:Type}(start:state 64 F)(lower floor:N).
Let root:=Yz.
Hypothesis Code:code start=Yi.
Hypothesis Arenas:forall p s args,reached root start p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s.
Let AtFloor(s:state 64 F):=Yg4i floor(globals s).
Let Valid p(s:state 64 F):=Yq8 p/\(lower<=clock s ->AtFloor s).
Let Closed p:=excludes_site YhN1 YmW p=true.
Lemma YhN2 p s q u:reached root start p s ->Yq8 p ->child_run p s q u ->YZO(Yg4i floor)lower q u.
Proof.
intros Site Pure Edge;destruct(YbLt p s q u Edge(YJ _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(Yg4n root start Code fp_dispatch_root floor lower Arenas(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Yg4m root start Code fp_dispatch_root floor lower Arenas p s q u Site Writer).
Qed.
Lemma YhN3 p s q u:reached root start p s ->Valid p s ->child_run p s q u -> (lower<=clock u ->AtFloor u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YBD _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YhN2 _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YhN2 _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YhN2 _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YhN2 _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YhN4:AtFloor start ->Yq8 root ->forall p s,reached root start p s ->YhN1 p=true ->lower<=clock s ->AtFloor s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(YbLt _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YhN3 _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(YeP YhN1 YmW cursor_excluded _ _ _ _ _ _ C Enter(YbLv f W)).
+right;exact(YAN YhN1 YmW cursor_excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaU YhN1 YmW cursor_excluded p s p s(YJ _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.
Theorem YhN5 {F}(s t:state 64 F)lower p old fresh:code s=Yi -> (forall q u args,reached Yz s q u ->YN q(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->reached Yz s p t ->(p=Ybl \/p=nonce_tail false) ->lower<=clock t ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fresh) ->w2n old<=w2n fresh.
Proof.
intros M A R Case Time H T.
destruct(YhN4 s lower(w2n old)M A(ex_intro _ old(conj H(N.le_refl _)))dispatch_directly_safe p t R ltac:(destruct Case as[->| ->];reflexivity)Time)as(fp&Ptr&Bound).
rewrite T in Ptr;injection Ptr as<-;exact Bound.
Qed.
  End Qc13.
Module Qc14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql7 Qc0p Qc13 Qy3 Qav QaF Q5T Qbd Qaf Qaq QzQ QJ Qbu QY QN Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Definition YhN6(d y:S)parent rec lower:Prop:=exists p a q z t v, (p=Ybl \/p=nonce_tail false) /\reached Yz d p a/\lower<=clock a/\ (q=Ybl \/q=Yfi) /\reached Yz d q z/\ evaluate(q,z)=(Some(panSem.Return v),t) /\lower<=clock t/\globals y=globals t/\ let mark:=Y8(memory y)rec 56 in FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord mark) /\ FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord mark) /\YhMZ y parent mark.
Lemma YhN7(d y:S)parent rec lower old top:code d=Yi -> (forall q u args,reached Yz d q u ->YN q(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->YhN6 d y parent rec lower ->FLOOKUP(globals d)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->let mark:=Y8(memory y)rec 56 in w2n old<=w2n mark<=w2n top/\YhMZ y parent mark.
Proof.
intros M A(p&a&q&z&t&v&P&At&Time&Q&Site&Run&Late&Exit&Old&Mark&Saved)Ptr End.
split;[split|exact Saved].
- exact(YhN5 d a lower p old _ M A At P Time Ptr Old).
- rewrite Exit in End.
assert(Ex:excludes_site Yg4f Yg4g q=true)by(destruct Q as[->| ->];vm_compute;reflexivity).
assert(Safe:Yq8 q)by(destruct Q as[->| ->];intros k In;vm_compute;reflexivity).
destruct(Yg4o q z(YJ _ _ M _ _ Site)Ex Safe(w2n(Y8(memory y)rec 56))lower(fun node u args Sub=>A node u args(reached_trans _ _ _ _ _ _ Site Sub))_ t Run Logic.I Late(ex_intro _ _(conj Mark(N.le_refl _))))as(fp&Fp&Le).
rewrite End in Fp;injection Fp as<-;exact Le.
Qed.
End Qc14.
Module Qc15.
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
Import QkL Qc12 Qc0p Qc14 Qbrr Qbg4 QcI QbW QaF Qao QbN QaG QbE QQ Qbz Qai Qqp Qaq QJ Qaj QN QG Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhN8 input ctxt s0 k lower(d s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->reached Yz d Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->(Ymv s \/YBk s) ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yae s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YhN6 d t ev r lower.
Proof.
intros D Root Site M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur.
destruct(YhN0 input ctxt s0 k lower s t ev rec D Root M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur)as(Mark&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
exists Ybl,s,Ybl,s,t,(ValWord(n2w 1)).
refine(conj(or_introl eq_refl)(conj Site(conj(N.le_trans _ _ _ Time Le)(conj(or_introl eq_refl)(conj Site(conj Run(conj Time(conj eq_refl(conj Mark(conj Mark Saved)))))))))).
Qed.
Lemma YhN9(d t u:S)parent rec lower:Yx u=Yx t ->YhN6 d t parent rec lower ->YhN6 d u parent rec lower.
Proof.
intros Eq(p&a&q&z&last&v&P&At&Time&Q&Site&Run&Late&Exit&Rest).
exists p,a,q,z,last,v;refine(conj P(conj At(conj Time(conj Q(conj Site(conj Run(conj Late _))))))).
split;[rewrite(f_equal snd Eq:globals u=globals t);exact Exit|].
unfold YhMZ;rewrite(f_equal fst Eq:memory u=memory t);exact Rest.
Qed.
Lemma YhNA(start s d y:S)parent prev tail lower:code d=Yi ->globals d=globals s -> (forall q u args,reached Yz d q u ->YN q(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->YbZ start s ->YU9 start y ->YaH s parent prev tail ->Yms s y parent prev -> (forall ev,YF y ev ->Yae y ev) -> (forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->w2n old<=w2n top) -> (~YF y parent ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->YhN6 d y parent rec lower) ->YbZ start y.
Proof.
intros M Eq Ar Bank Live Chain(Obs&Len&Case)Pl Mono Capture.
destruct Case as[(E&C&_) | (child&rec&kind&msg&E&C&Fr&Gap&High&NZ&Link&_)].
- refine(YhMa start s y parent prev tail parent prev Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;left;exact(conj eq_refl(conj eq_refl(Mono old top A B))).
- refine(YhMa start s y parent prev tail child rec Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;right;exists kind,msg;split;[exact NZ|split;[exact Link|]].
assert(Diff:~YF y parent).
{ destruct Bank as(e&r&frames&root&stack& ((A0&R0&_) &_) &Nest&_).
destruct Chain as(A1&R1&_).
unfold YF in A0;rewrite A1 in A0;injection A0 as<-;rewrite R1 in R0;injection R0 as<-.
destruct(YaL _ _ _ Nest)as((_&Sep&_) &_).
intro Same;unfold YF in E,Same;rewrite E in Same;injection Same as ->;lia. }
exact(YhN7 d y parent rec lower old top M Ar(Capture Diff rec C)ltac:(now rewrite Eq)B).
Qed.
End Qc15.
Module Qc16.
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
Import QkL Qc15 Qc14 Qbrs Qbrr QcI QT QU Qf6 QaF Q5T Qao QbN QaG Qfo QbE QQ Qbd Qaz Qaq QJ Qab Qa9B QgH QN QKi Qap QfN Qar QFC QaV QZ QbM Qc10.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNB(start d y:S)rec:=forall t,memory t=memory y ->clock t<=clock(snd(evaluate(Yz,d))) ->YbMO start t rec.
Lemma YhNC(start d y mid:S)rec p h r:reached Yz d p h ->evaluate(p,h)=(r,mid) ->memory y=memory mid ->YbMO start mid rec ->YhNB start d y rec.
Proof.
intros Visit Run Mem Pair t E Time.
pose proof(YaP _ _ _ _ Visit)as H;rewrite Run in H;cbn[snd]in H.
apply(YbMP start mid t rec Pair ltac:(lia));unfold Yl;now rewrite E,Mem.
Qed.
Definition YhND(start d y:S)ev lower:Prop:= ~YF y ev ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->YhN6 d y ev rec lower/\YhNB start d y rec/\ (forall c,YF y c ->YhMv y c rec).
Theorem YhNE op(start a out:S)ev rec lower:List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Yms a y ev rec/\YhND start a y ev lower) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yr0 a y ev rec) ->evaluate(Yz,a)=(None,out) ->Yms a out ev rec/\YhND start a out ev lower.
Proof.
intros Kind Fetch M Fe Gap Success Failed Call.
pose proof(reached_root Yz a)as Site.
split.
- exact(Yh67 op Yz a a out ev rec Kind Site Fetch M Fe Gap(fun h y r V E R=>proj1(Success h y r V E R))Failed Call).
- set(en:=YaY a(n2w op)).
pose proof(YiG Yz a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN0 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNr op Valid))as Fn.
destruct(YaC YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
+destruct(YAR Yz a en z op _ _ rv(Yh66 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YhND start a(Yj z)ev lower).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
+destruct(YAQ Yz a en z op _ _ exn(Yh66 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Bad:Yr0 a z ev rec).
{ change(Yr0 a(Yj z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
intros No;exfalso;apply No;change(YF(Yj out)ev);rewrite End.
change(YF u ev);unfold YF;rewrite Keys by(now left);exact Ez.
Qed.
Definition YhNF(start s y:S):= (forall e,YF s e ->~YF y e ->forall r,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord r) ->YbMO start y r/\ (forall c,YF y c ->YhMv y c r)) /\ (YU9 start y ->(forall e,YF y e ->Yae y e) ->YbZ start y).
Theorem YhNG op(start s a out y:S)ev rec tail lower:YbZ start s ->clock y<=clock out ->YaH s ev rec tail ->Yj a=Yj s ->Yj y=Yj out -> (forall p u args,reached Yz a p u ->YN p(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->lower<=clock out ->List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Yms a y ev rec/\YhND start a y ev lower) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yr0 a y ev rec) ->evaluate(Yz,a)=(None,out) ->YhNF start s y.
Proof.
intros Bank Bound Chain E End Ar Time Kind Fetch M Fe Gap Success Failed Call.
destruct(YhNE op start a out ev rec lower Kind Fetch M Fe Gap Success Failed Call)as(Result&Switch).
assert(Sw:YhND start a y ev lower).
{ change(YhND start a(Yj y)ev lower);rewrite End;exact Switch. }
split.
{ intros e A;pose proof(proj1 Chain)as B;unfold YF in A,B;rewrite B in A;injection A as<-.
intros No r Cur;destruct(Sw No r Cur)as(_&Origin&Ready);split;[|exact Ready];apply(Origin y eq_refl);rewrite Call;exact Bound. }
intros Live Pl.
refine(YhNA start s a y ev rec tail lower(proj1 M) (f_equal globals E)Ar Bank Live Chain _ Pl _ _).
- change(Yms(Yj s)(Yj y)ev rec);rewrite<-E,End;exact Result.
- intros old top Ptr Top.
rewrite<-(f_equal globals E:globals a=globals s)in Ptr.
rewrite(f_equal globals End:globals y=globals out)in Top.
destruct(Yg4p a out(w2n old)lower None(proj1 M)Ar Call Logic.I Time(ex_intro _ old(conj Ptr(N.le_refl _))))as(fp&F&FloorEnd).
rewrite Top in F;injection F as<-;exact FloorEnd.
- intros No r Cur;exact(proj1(Sw No r Cur)).
Qed.
End Qc16.
Module Qc17.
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
Import Qbur QnK QbWX Qep QmI QzT Qbfu QbbM QDp QcI Qas QT Qaw QdU Qan QaF FrameIterationWork Qa4 Q5T QbT QbN QaG Qfo QbE Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qbz Qb6 Qac Qai Qaq QJ QaV Qab QY QN QG Qay Qar.
Import Qc16 QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNH lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->Yln x ->evaluate(YR,dec_clock x)=(None,y) ->YV2(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybj(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yj en=Yj x ->List.In(w2n b)[240;241;242;244;245;250] ->YaH x ev rec tail ->Yae x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) ->YhND start en z ev lower) ->YhNF start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena(base&credit& (_&e&q&A&_&Al&_) &_)Run(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)Rule.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
pose proof Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buffer&_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
assert(C:YaH x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof(Ygk x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr)))).
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Disp.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Disp))as EndTime.
rewrite Call in EndTime;cbn[snd]in EndTime.
refine(YhNG(w2n b)start x en u y ev rec tail lower Bank(Ya8 _ _ _ _ _ _ _ _ Site Run Call)C eq_refl End _ EndTime Bytes Fetch Mx Fr Gap _ _ Call).
{ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Equal;exact(Yac _ _ _ D)).
exact(Yg4h start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Disp Sub))Low). }
all:intros h z v Hit H Body;pose proof(YhCW start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out.
- exact(conj Out(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body(ex_intro _ v eq_refl))).
- exact(Out eq_refl).
Qed.
End Cleanup.
End Qc17.
Module Qc18.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QXM QgL Qbls QbfL QbfP Qyp QKp Qblt Qy3 QdA Qb3 Qas QZ Qhh QT QU QbW QaF Qao Qbj QaE QQ Qa9 Qac QJ Qab QY Qnl QN Qdf QaG QG Qay Qba QnC QFa QbdT Qaa.
Import lemmas.
Import QJn QbE QEJ Qah Qbu QbM QRQ QbfP Qyp.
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
Theorem YhNI input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YguZ s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,YggX t r stop o/\ reached(creation_body second)h(nonce_tail false)after/\ evaluate(nonce_tail false,after)=(o,stop) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ya after(strlit "sender_address")sender/\Yct bs tx msg fence first after sender/\ Ya after(strlit "contract_address")ca/\Ycj after bs tx msg fence first ca/\ YaB s ev rec/\ Yae after ev/\record_words s after rec/\YpH s after ev/\ YguX s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back&_& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&_&entry&after&stop&sender&Witness&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU7 prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(YggZ _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p&c&_&_&Original&Old&_&_&_&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_).
pose proof(proj1 Pre)as(E0&C0&_);pose proof(proj1 Old)as(E1&C1&_).
unfold YF in E0,E1;rewrite E0 in E1;injection E1 as<-;rewrite C0 in C1;injection C1 as<-.
split;[exact Original|].
split.
{ destruct(proj1(proj2 LiveU))as(ptr&Name&Base&Len&Fit).
destruct Witness as(_&Mark&_&_&v&fin&RunC&BackC).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Mark)))))as Me.
exists ptr;split.
- rewrite(f_equal globals BackC:globals after=globals fin).
rewrite(YggK entry fin guestFn_modify_state_commit v(proj1 Me) (or_intror(or_intror eq_refl))RunC(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(Keep:forall i,i<=40 ->Y8(memory after)ev i=Y8(memory entry)ev i).
{ intros i Small;unfold Y8;rewrite High;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Keep by lia;exact(conj Base(conj Len Fit)). }
split.
{ intros i I;unfold Yl.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up)i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_&_&_&_&Hi) &_);exact(Hi q H). }
exact(YguY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender D Site(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))SK Before After HighGap Fr Gap Witness LiveU Stack High(proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem YhNJ input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->mapped h ->YguZ s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,YggX t r last o/\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after YWV site/\ Yq7 o/\evaluate(YWV,site)=(o,last) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl after ev 168/\Yl site m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first after sender/\Ycj site bs tx msg fence first ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YaB s ev rec/\ Yae after ev/\record_words s after rec/\YpH s after ev/\ YguX s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhNI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(YggE a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygge x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Sp(conj Fp Family))))))))).
refine(Yci a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yje a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
Theorem YhNK input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->mapped h ->YguZ s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ (evaluate(creation_body second,h)=(r,t) ->YbMK start t sp fp) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ Yq7 o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiW en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first after sender/\Ycj en bs tx msg fence first ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YaB s ev rec/\ Yae after ev/\record_words s after rec/\YpH s after ev/\ YguX s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhNJ input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(Yggg site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split.
{ intro Full.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Via Sub))as Here.
exists(panLang.Call(Some(None,None))(strlit "start_child")create_args),site,create_args.
split;[eapply reached_child;[exact Here|apply seq_left_run]|].
split;[split;reflexivity|split;[|exact(conj Ms Fs)]].
pose proof(Ya8 _ _ _ _ _ _ _ _ Sub Full Tail).
pose proof(evaluate_clock _ _ _ _ Tail);lia. }
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yl;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(Yci site en bs tx msg fence first ca(Ya4 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qc18.
Module Qc19.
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
Import QnC QXM QgL Qbls QbfD Qblw Qblt Qc18 QbE Qbki QHA QbfW Qblx QzY Qy3 QdA QFa QDp QbWT Qas QZ Qhh QT QU QbW Qan QaF Qaa QbK Qao Qbj QEJ QaE QQ Qa9 Qac Qai QzQ QJ Qab QY Qnl QN Qkl Qdf QG Qay Qba QRQ QbfP Qyp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhNL input ctxt initial k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YguZ s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->exists a z last ev rec ca sender sp fp m v, (evaluate(creation_body second,h)=(r,t) ->YbMK boot t sp fp) /\ reached(creation_body second)h(nonce_tail false)a/\ reached Yz d Yfi z/\evaluate(Yfi,z)=(Some(panSem.Return v),last) /\ Yj t=Yj last/\mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "child_mem_mark")fp/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first z sender/\Ycj z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ YaB s ev rec/\Yae a ev/\record_words s a rec/\YpH s a ev/\ YguX s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb/\ YgsL s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhNK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&Pair&At&Next&Flow&Run&Cm&Kind&Ca&Mark&MemoryMark&Off&Size&Scalars&Low&Bound&Room&_&Gl&From&Cell&_&_&Outside&Fr&Gap&Stack&T&Sender&K&Sp&Fp&Orig&Placed&Saved&Above&Watch&Step).
destruct Result as[(rv&w&Value&Ret)|(ex&Err&Same)];[|congruence].
pose proof(Yggi a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygh2 en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(YggJ en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(fault&Fail&_)|(v&depth&Done&_&_&Open&Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ygui input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Site Path U P Time Floor(YjO boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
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
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact MemoryMark]|split;[exact Fp|]].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;exact Fp|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Ca]|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgL a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
refine(conj Orig(conj Placed(conj Saved(conj Above(conj(conj Watch Step)_))))).
exact(Yguh input ctxt initial k sys d s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qc19.
Module Qc1A.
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
Import Qbfc QZ Qhh QT Qa2 QU QQ Qm8 QzQ QJ Qab Qaj QGX Qm4 QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhNM {F} root(start z t:state 64 F)m ca ev rec sp ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->YiW z(strlit "csnap"::YfT) ->Ya z(strlit "child_mem_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start Yfi z ->evaluate(Yfi,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yh guestFn_frame_open)en/\Yj en=Yj z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\ Yl entry cr 56=panSem.Word sp/\ (forall mark,Ya z(strlit "child_mark")mark ->Yl entry cr 48=panSem.Word mark) /\ (forall a,~YKi cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(Ygh9 root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y5A en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbQB en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:YiW ready(strlit "csnap"::YfT))by(unfold YiW,Ya;rewrite L;exact Sc).
destruct(YdAB root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Ss&Sp&Links&Other&Call&End).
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
End Qc1A.
Module Qc1B.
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
Import QCT QXM Qc19 QwQ QHh Qc1A Qblt Qbff QHj QzY Qc0p Qc14 Qy3 QbgP Qbg7 Qbg6 QdA Qb3 QDp Qez Qas QZ QT Qhw QdU Qan QaF Qaa QbK Qbj QaG QaE QQ Qa9 Qbz Qai QzQ QJ QaV Qab Qaj Qbu QY QN QG Qay Qae Qba Qar QFC QbfP Qyp Qc10 Qah Qcl Qju.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhNN input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YguZ s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->forall root stack parent cont tail l,nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->exists a fp cr,reached(creation_body second)h(nonce_tail false)a/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\Y8(memory t)cr 56=fp/\ (evaluate(creation_body second,h)=(r,t) ->YbMO boot t cr) /\ (forall c,YF t c ->YhMv t c cr) /\ YhN6 d t parent cr lower.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhNL input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&fp&m&v&Pair&Nonce&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Mark&Fp&Zp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&Placed&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YhNM Yz d z last m ca ev rec fp v Mz Cm Kind Sc Mark Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&SavedFp&SavedSp&Other&Call&End).
pose proof(YZz input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:YzG entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YgiP input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv&OldCur&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in OldEv,E0;rewrite OldEv in E0;injection E0 as<-.
rewrite OldCur in R0;injection R0 as<-.
exists a,fp,cr;split;[exact Nonce|split;[exact Fp|split]].
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- assert(LoadMark:Y8(memory t)cr 56=fp).
{ change(theWord(Yl t cr 56)=fp);unfold Yl;rewrite Memory, (Watch _(Y7i child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yl in SavedFp;rewrite SavedFp;reflexivity. }
split;[exact LoadMark|].
split.
{ intro Run;exists sp,fp;split;[|split;[|exact(Pair Run)]].
- unfold Yl;rewrite Memory,(Watch _(Y7i child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(SavedSp sp Sp).
- unfold Yl;rewrite Memory,(Watch _(Y7i child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact SavedFp. }
split.
{ assert(Init:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Aop:YZ op)by(change(YZ(Yj op));now rewrite E).
assert(Sm:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(now rewrite Ge).
assert(Fm:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(now rewrite Ge).
assert(Evop:YF op ev)by(unfold YF;now rewrite Ge).
assert(Low:w2n fp<=w2n m).
{ destruct Aop as(h0&f0&s1& (_&F&S1) &_&_&_&L&_).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord s1))in S1.
change(FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord f0))in F.
rewrite Fm in F;rewrite Sm in S1;injection F as<-;injection S1 as<-;exact L. }
pose proof(YHC op opened ev m fp m _ _ Mop Evop Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybt op m 120)Open)as CodeRoom.
pose proof(YhMy input ctxt s0 k lower op opened entry final ev(n2w 2)m fp m _ child cr out D Init(reached_trans _ _ _ _ _ _ Site Path)Mop Aop ltac:(unfold empty_word;now rewrite Ge)Evop ltac:(exists rec;now rewrite Ge)Tag Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybt op m 120)CodeRoom Open G Other(reached_trans _ _ _ _ _ _ Site At)Act C Fc Link(or_intror Start)U P TimeE Call)as St.
pose proof(YhMx final t child cr Exit St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-. }
exists(nonce_tail false),a,Yfi,z,last,v.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Reach))as TL.
rewrite Eval in TL;cbn[snd]in TL.
assert(TA:lower<=clock a).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Via Nonce))as BeforeRun.
pose proof(evaluate_clock(nonce_tail false)a)as BoundA.
destruct(evaluate(nonce_tail false,a))as[o0 t0]eqn:Ea.
specialize(BoundA _ _ eq_refl);cbn[snd]in BeforeRun;lia. }
refine(conj(or_intror eq_refl)(conj(reached_trans _ _ _ _ _ _ Via Nonce)(conj TA(conj(or_intror eq_refl)(conj Reach(conj Eval(conj TL(conj(f_equal globals Back:globals t=globals last)_)))))))).
rewrite LoadMark;split;[exact Fp|split;[exact Zp|]].
destruct Placed as(ptr&Ptr0&Base&Len&Fit);rewrite Fp in Ptr0;injection Ptr0 as<-.
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory a)ev i).
{ intros i BoundI;unfold Y8;rewrite AboveChild,High;try reflexivity;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhMZ;rewrite !Fields by lia;auto.
Qed.
End Qc1B.
Module Qc1C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc16 QCi QW6 Qbc5 QB3 QXM Qblg Qblf Qbla Qblt Qc1B QbwS Qy3 QbYa QbgF Qbfz Qbfu QbYc QDp QbYi QRA QZ QT QbFA Qky QdZ QdU Qan QaF Qaa FrameIterationWork QbK QbT QaG Q61 QaE Qfs Q49 Qbn QaM QQ Qa9 Qbz QwD Qac Qai QJ QaV Qab QY QN QG Qay Qae.
Import Qc10.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhNO: ~YF t ev ->Ygtt s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y8N s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFB s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhNP(z:S): (forall q,YeR ev rec q ->(forall i,List.In i Ykg ->q<>(ev+n2w i)%w) ->Ye9 ev rec q ->cellP s ev rec q(memory s q) ->Ylr s z bs tx msg fence first ev rec q) ->YsR z t ev ->YF t ev.
Proof.
intros Watch Tail.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y8N s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFB s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhNQ post last ca o:YguC s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true -> (forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yj last=Yj stop ->YsR after t ev) ->YF t ev.
Proof.
intros(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund.
refine(YhNP post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yl in*.
+rewrite<-Keep;[exact L8|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhNR(s d h t:S)second r hp root stack parent cont tail l:Yghz bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Yn s hp ->w2n hp<=scratchStart ->~YF t parent ->Ygio bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj pre ->Yghy bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YF in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct(YhFH s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l hp Nest X Hp Hi Ok(Y0u pre parent))as(K&A).
apply Lost;change(YF(Yj t)parent);rewrite Back;exact A. }
destruct(YRt h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target YjF[] (creation_body second)=Some(YDm second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhc _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(YAD _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail0&root0&stack0&_&_&hp1&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY5 en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(Ygin en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhNS(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let d:=Ybj(YaX s)pc in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ye2 bs tx msg fence first s ->Yghz bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->reached Yz d(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) ->YhND start d t parent lower.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Ret Lost cr Cur.
assert(Flow:((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)))by now left.
pose proof(reached_trans _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(heap&Heap&_&Hi&_).
pose proof(YhNO s t parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YhNR bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact I|reflexivity]).
pose proof(YguG s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq(Yog bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(Ygua s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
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
exact(YhNQ s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap Nest X Heap Hi _ last ca o Nonce Reject).
- destruct(YhNN input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness Ret root stack parent cont tail l Nest X)as(a&fp&cr0&Reach&_&C&_&Pair&Ready&Keep).
rewrite Cur in C;injection C as<-;split;[exact Keep|].
split;[|exact Ready].
exact(YhNC start d t t cr _ _ _ Via Run eq_refl(Pair Run)).
Qed.
End Loss.
End Qc1C.
Module Qc1D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc16 Qc15 QbwS QbeS QbeU QPc QbYa Q3q Qbg4 QbYl QbYc QbYi QyV QT QbW QdU QaF Qaa Qbo QbE Qah Qbn QaM QQ QbM Qbz Qbd QwD Qac Qai QJ Qaj QY QN QG Qk4 Qae Qar Qc11 QaG Qc10.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNT input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->reached Yz d(Yh f)h ->lower<=clock t -> (f=guestFn_op_call \/f=guestFn_op_callcode) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) -> (forall target u en,caller_path Yb5 target u(Yh f)h ->reached(Yh f)h Ybl en ->Yx en=Yx u ->YFC u en ->YBk en) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) -> (forall pre,evaluate(before_mark Yb5(Yh f),h)=(None,pre) ->Yae pre ev) ->YhND start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready Rows HRun Flow Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->Yx pre=Yx en ->YaB en ev rec).
{ intros pre en rr Pre L Data.
apply(YeA pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QwD.Yev s ev(ev+n2w 88)%w)as Own.
destruct(YFB s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y8N s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->YsR pre t ev ->YhND start d t ev lower).
{ intros pre rr Pre L Tail.
destruct(YhFH s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
intro No;contradiction. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybl en ->evaluate(Ybl,en)=(rr,mid) ->YZ en).
{ intros en mid rr R Eval.
pose proof(Ya8 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(YgeM h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ exact(Reject t _ Early eq_refl(Y0u t ev)). }
destruct(classic(YsR pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yh f)h Ybl en ->YZ en).
{ intros en Here;destruct(evaluate(Ybl,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(Ygeb f h t r ev Kind Mh Flow Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0& (target0&Path0) &Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
intros _ cr Ct.
split.
2:{ pose proof(YhNC start d t mid cr _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach)Call(f_equal memory Back) )as FromRun.
rewrite(f_equal globals Back:globals t=globals mid)in Ct.
destruct(YhMz input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call cr Ct)as(Origin&ReadyChild&_).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(YhMx mid t child cr(f_equal(@Yx _)Back) (ReadyChild child _)).
unfold YF in ActiveChild|-*;now rewrite(f_equal globals Back:globals t=globals mid)in ActiveChild. }
refine(YhN9 d mid t ev cr lower(f_equal(@Yx _)Back)_).
refine(YhN8 input ctxt s0 k lower d en mid ev rec D Root(reached_trans _ _ _ _ _ _ LocalHit Reach) (path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call _ cr _).
- unfold Yae;rewrite<-(f_equal fst Mem:memory pre=memory en),<-(f_equal snd Mem:globals pre=globals en).
exact(Pl pre Run).
- rewrite(f_equal globals Back:globals t=globals mid)in Ct;exact Ct.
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
Import QCi QbwV QuQ Qbwd Qbbr Qbwe QbWk Q7H QbcB QS9 QbdB QPb QYM Qbd3 QXm Qbg9 QdA QFa QVX Qbmv QI2 QbYd QbYe QSu QN5 QbwZ QDp QbWT Qas QyV QZ QT QkX Q0w QDd QbW Qan Qao Qb9 Qbo QaG Qfo QbE Qah QaE Qfs Qbn Qqh QdH Qml QQ Qa9 QfO Qac Qai Qaq QJ Qab Qaj QY QN QG Qay QCI Qak QbS4 Qar Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhNU input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YgRu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcC bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygav s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhFc address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YgiT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypj x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSg x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypj x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0s start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgXt s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhFW start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yrd s x z rec Rx(Y6t start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY2 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6f _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGN start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeY f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb5(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGb bs tx(set_locals ls'(dec_clock y)))as Key.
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
apply Join;[exact Lz|exact(Yrd s x z rec Rx W)|].
exact(YhFd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGt(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRg op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y80 x ev ls Fr(proj2(proj2 I0))).
exact(YgRf op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6K s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgRc x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yrd s x z rec Rx(YTl x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb5(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y4m en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(Y0s start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYP s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhFN start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yrd s u y rec Ru(YTl u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yrd s x y rec Rx Kp)(Pass(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yrd s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yys _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc1E.
Module Qc1F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc16 Qbdv QmI Qc1D Qbdt Q7H QbcB Qbds Qbg8 QDp QbWT QbuE QcI Qas QyV QT Qan QaF FrameIterationWork Qbo QaG Qfo QbE Qah Qzy QaE Qos Qml QQ QbM Qbz Qac Qai QJ Qab QY QN QG Qay Qar.
Import Qc1E QbyC QPb Qbfu QdJ.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNV input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->forall d op h t ret ev,reached YR(dec_clock x)Yz d ->Yj d=Yj x -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj d ->YF x ev ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->YhND start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yj h=Yj(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPQ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkA(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkN bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(before_mark Yb5(Yh(Yax op)),h)=(None,pre) ->Yae pre ev)).
{ intros pre Exec.
pose proof(YhNU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec I Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhNT input ctxt s0 k lower(dec_clock x)d h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygd2(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgiS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygcz(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygcx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(YhB7(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qc1F.
Module Qc1G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc16 Qc15 QbwS QPc QbYa QbYl QbYc QbYb QT QbW QdU QaF Qaa QbE Qah QFI QbDw Qbn QaM QQ QbM Qjy Qbz Qbd QwD Qac Qai QJ Qaj Qly QY QN QG Qk4 Qae Qar Qc11 QaG Qc10.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNW input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->reached Yz d(Yh f)h ->lower<=clock t -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(Ydw(Yh f),h)=(rr,pre) ->YaZ rr ->YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) -> (forall pre,evaluate(Ydw(Yh f),h)=(None,pre) ->Yae pre ev) ->YhND start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(Ydw(Yh f),h)=(rr,pre) ->YaZ rr ->Yx pre=Yx en ->YaB en ev rec).
{ intros pre en rr Pre L Data.
apply(YeA pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QwD.Yev s ev(ev+n2w 88)%w)as Own.
destruct(YFB s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y8N s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Ga:forall en mid rr,reached(Yh f)h Ybl en ->evaluate(Ybl,en)=(rr,mid) ->YZ en).
{ intros en mid rr R Eval.
pose proof(Ya8 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f))=fst(Ylp(Ypt op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target YgC[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as(value& ->);intros Pl No cr Ct.
- destruct(YfR1 op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A&Cur& (empty&Empty) &_).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exfalso;apply No.
refine(proj2(YhFH s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_)).
exact(YgQy h pre en mid post fin t f ev flag value Mh Prefix Data R(YgQs en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
2:{ pose proof(YhNC start d t mid cr _ _ _(reached_trans _ _ _ _ _ _ LocalHit R)E(f_equal memory Eq) )as FromRun.
rewrite(f_equal globals Eq:globals t=globals mid)in Ct.
destruct(YhMz input ctxt s0 k lower en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ R HRun E))E cr Ct)as(Origin&ReadyChild&_).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(YhMx mid t child cr(f_equal(@Yx _)Eq) (ReadyChild child _)).
unfold YF in ActiveChild|-*;now rewrite(f_equal globals Eq:globals t=globals mid)in ActiveChild. }
refine(YhN9 d mid t ev cr lower(f_equal(@Yx _)Eq)_).
refine(YhN8 input ctxt s0 k lower d en mid ev rec D Reach(reached_trans _ _ _ _ _ _ LocalHit R) (path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P _ E _ cr _).
+exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ R HRun E)).
+unfold Yae;rewrite<-(f_equal fst Data:memory pre=memory en),<-(f_equal snd Data:globals pre=globals en).
exact(Pl pre Prefix).
+rewrite(f_equal globals Eq:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qc1G.
Module Qc1H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc16 Qbd8 QmI QbYu QbdA Qc1G QSu QDp QbWT QcI Qas QT Qan QaF FrameIterationWork QaG Qfo QbE Qah Qzy QaE Qos QQ QbM Qbz Qac Qai QJ Qab Qly QY QN QG Qay Qar.
Import Qc1E QbyC QPb Qbfu QdJ.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhNX input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->forall d op h t ret ev,reached YR(dec_clock x)Yz d ->Yj d=Yj x -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj d ->YF x ev ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) ->YhND start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yj h=Yj(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(Ydw(Yh(Yax op)),h)=(None,pre) ->Yae pre ev)).
{ intros pre Exec.
pose proof(YhII(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre(Yax op)None ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec I Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked)) (conj Ix(conj TxOrder(proj1(proj2 Old)))))as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhNW input ctxt s0 k lower(dec_clock x)d h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygat input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(Ygaq(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRo(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgRY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
Qed.
End Setup.
End Qc1H.
Module Qc1I.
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
Import Qc17 Qc1C QnK QbWX Qep QmI Qc1F QzT Qc1H Qbfz Qbfu QbbM QDp QbWT QcI Qas QT QdU Qan FrameIterationWork Qa4 QaG Qfo Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qac Qai QJ QY QN QG Qa3 Qay Qar.
Import Qc16 QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNY lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->Yln x ->evaluate(YR,dec_clock x)=(None,y) ->YV2(dec_clock x)y ->YhNF start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch.
refine(YhNH start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank|-*.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Qother].
{ exact(YhNX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yog bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev Site Frame Quiet Hit H(proj1 C)Body Flow). }
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Pother].
{ exact(YhNV bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yog bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev Site Frame Value Hit H(proj1 C)Body(or_introl Flow)). }
assert(Cases:List.In(w2n b)[240;245])by(cbn[List.In]in Kind|-*;intuition congruence).
destruct Pc as(pc& ->).
assert(Cre:exists second,Yax(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Cases as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
pose proof(Yog bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YjO _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ygi0 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof Bank as(e&q&rest&root&stack&Live&Nest&Spill&_).
destruct C as(E&R&Chain).
pose proof(proj1 Live)as(Act&Cur&_).
unfold YF in Act;rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
pose proof(Ymx x ev rec _ Spill _ Chain)as Same;injection Same as<-.
pose proof(Ygk x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
exact(YhNS bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow).
Qed.
End Cleanup.
End Qc1I.
Module Qc1J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHv QHZ QT QU QbF9 QaF Qfo QaU QbF6 QQ Qbd Qaz QJ Qab QgH QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNZ(s u:S)op:let Q:=@YHb HostMemory.HostMemory in mapped s -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaC YE Yz s)as(j&W).
pose proof(YiG _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg2 s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYC _ s _ z op rv C Cen Hop DL Run)|exact(YfXu _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Ydcc t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYD _ s _ z op exn C Cen Hop DL Run)|exact(YfXv _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
exact(YfeB s z u exn Mz(Ydcc t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))Handler).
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
Import Q7H QPb QbyC QFa QDp QHZ QbDv Qsa QbHr Qas QT Qe0 QbW Qan Qao QbE QFI QaE QaU QbDw Qbn Qml QaM QQ Qjy Qa9 Qac Qai Qqp QJ QaV Qab Qaj Qly QN QG Qay Qk4 Qar.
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
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhNa x ev rec:Live ev rec(ev+n2w 112)%w x ->Yjo x ev rec.
Proof. intros(((_& (St&_) &_) &_) &Buf&_);exact(conj St Buf). Qed.
Lemma YhNb input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let Qr:=@YHb HostMemory.HostMemory in(forall pre en mid,evaluate(Ydw(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybl en ->Ymv en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->Qr mid) ->Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhII s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydw(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f0))=fst(Ylp(Ypt op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgC[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f0)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- destruct(YfR1 op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ change(YHb(Yj t));rewrite(One Yes).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Ytt pre en ev rec(eq_sym Data)(YhNa pre ev rec LiveP))as Ben.
destruct(YfQz en mid ev rec flag(path_mapped _ _ _ _ Mh R)Fr Ben E No)as(_&Bmid).
pose proof(Ytt mid post ev rec(f_equal Yx Fp)Bmid)as Bpost.
pose proof(Ys7 QFI.after_started post fin ev rec 1 _ started_tail_checked Mp Fr Bpost Tail I)as Bfin.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(Ytt fin t ev rec(f_equal Yx Exit)Bfin).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfR2 op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YhNa t ev rec(proj1(Prefix t _ Early eq_refl))). }
pose proof(Ytt pre en ev rec(eq_sym Data)(YhNa pre ev rec(proj1(Prefix pre None Run I))))as Ben.
pose proof(Yfe5 en mid ev rec exn(path_mapped _ _ _ _ Mh R)Fr Ben E)as Bmid.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(Ytt mid t ev rec(f_equal Yx F)Bmid).
Qed.
End Loss.
End Qc1K.
Module Qc1L.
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
Import QQ QZ Qao Qa3 Qoa Qa6 QaZ QJ Qk4 QaM Qaj Ql3 Qbm Qba.
Import alignment.
Import QGm Qac QY Qar Qbu Qcl Qil Qah QgM Qju QbK QG QbJ QJ.
Import SourceSemantics Parameters.
Import Quc Qae.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbj QG9 QdH Qjv QG6 ProtectedGlobal Qau Qa8.
Import QbE1 QaiZ QbE QUa Qjr Qqp Qab Qaj Qadf QEV QeY Qb4S.
Theorem YhNc input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->YeZ s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en opened child,reached Ybl s(Yh guestFn_frame_open)en/\reached QG.entry_call start(Yh guestFn_frame_open)en/\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\Yae opened child/\w2n child+280<=w2n ev/\ YR6 opened child 168 264/\YR6 opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya7 opened child childrec) /\(YeZ opened bs pl rows n bo arr tx log builder rootmsg fence first/\Ydh opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\ exists ready endcall rv,reached Ybl s Qhh.Ynz ready/\Yj ready=Yj opened/\Qhh.YiW ready(strlit "csnap"::Qhh.YfT) /\evaluate(Qhh.Ynz,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yl ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Ymv s ->YiQ ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeV input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdDe s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(YdDj Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:Y8(memory en)msg 152=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;unfold Yl in Addr;rewrite Addr;reflexivity. }
assert(B:Y8(memory en)msg 160=Y8(memory s)ev 176).
{ unfold Y8;rewrite Mem;unfold Yl in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbJ _ _ _ _ Reach),(YbJ _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(exact(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yq6 en)by(exact(YeV input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YXc en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y7T en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yczw input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M ltac:(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YVs en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40) (Ybt en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
destruct(YdZX en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split;[exact Buffer|split]]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(YtR _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yx _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yl(Yj ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiQ(Yj ready)msg);rewrite AF;change(YiQ opened msg).
apply(YdDR site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbJ _ _ _ _ LocalOpen),(YbJ _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yx _)AF)as Frozen;change(Yx ready=Yx opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbN key _(YbK key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
split.
{ apply(Yeqc s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YdDO s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yn in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End Qc1L.
Module Qc1M.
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
Import QjZ QeY QbE QdS.
Lemma YhNd {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start Ynz s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yae s child ->Ya7 s child rec ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first child a b ->YiW s(strlit "csnap"::YfT) ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yh guestFn_frame_start)en/\mapped en/\ Yae en child/\Ya7 en child rec/\(YeZ en bs pl rows n bo arr tx log builder msg fence first/\Ydh en bs pl rows n bo arr tx log builder msg fence first child a b) /\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap Buffer(Ev&Cur&Empty&Stack)Ix G Keys Run.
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
assert(Buf:Yae en child).
{ apply(Yjs s en child);[now rewrite Gl| |exact Buffer].
intros i I;apply Header;unfold YnG in I;lia. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact Buf|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]]].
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
End Qc1M.
Module Qc1N.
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
Import QdD QUa Qqp Qjr QSx QeY Qc1L Qc1M QbE QdS.
Theorem YhNe input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->YeZ s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybl s(Yh guestFn_frame_start)head/\ YH child/\Yae head child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ YeZ head bs pl rows n bo arr tx log builder rootmsg fence first/\YgF head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymv s ->YiQ head(Y8(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YhNc input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en&opened&child&_&_&Open&Active&Fr&Bo&SeparatedRanges&_&_& (cr&Low&Gap&Stack) & (Io&Rows) &ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhl opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YhNd Ybl s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap(Yee opened ready child(f_equal(@Yx _)AF)Bo)St(YMF opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head&last&out&R&Map&Bh&S& (Ihead&Gout) &Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj Bh(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_)))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Y8(memory head)child 112=cm).
{ unfold Y8;rewrite HighHead.
- unfold Yl in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdDR ready head cm(w2n child)Room ltac:(lia));[rewrite(YbJ _ _ _ _ R),(YbJ _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End Qc1N.
Module Qc1O.
Import QbBs.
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
Import Qym Qf2 QAy Qko QLR QrX Qvk ShaEffect RmdEffect QdK QEW QJy QKG QLd Qys Qao QG QJ Qaq Qaf QN QT QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition omitted3:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:forallb(fun f=>YzJ f||memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits:forallb(fun r=>forallb(fun f=>YeRB isW3(Qf2.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases f:isW3 f=true ->YzJ f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yso in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yso;exact Other.
- apply Yso in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->YpT r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YhNf input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGZ isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydhh isW3 wreq3 spT3 _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQD r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQF r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQG r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfGa s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeRi r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeRj r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YeRD isW3(Qf2.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qc1O.
Module Qc1P.
Import QbBs.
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
Import Qf2 Qym QZj QAy Qko QD6 QLR QrX Qvk QEW QKG QLd Qys Qao QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example batch1_call_check:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)YzJ)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check:YTS isW3(Qf2.bodyof b2R)b2S YzJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable r:In r closed ->YpT r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YhNg input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGZ isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _[]scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(YdxI r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdxH r Batch)).
- exact(YdxJ r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)YzJ b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdxK r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfGa s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YhNh input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(Qf2.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->Ypf a caller(Qf2.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YpT b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller b2R args(Qf2.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGZ isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf2.bodyof b2R)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEL).
- exact(YfEM scratchStart en(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW3(Qf2.bodyof b2R)en b2S YzJ b be p s f actual(proj1 Map)batch4_call_check At Called Summary)as Standard.
pose proof(YDE caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEN scratchStart en(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfGa s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qc1P.
Module Qc1Q.
Import QbBs.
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
Import QCy Qf2 QAy Qko QLR QrX Qvk QEW QKG QLd Qys Qao QbBW QyK Qcf Qav QY QdK QG QJ Qaq Qaf QN QT QaP Qp8 QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:forallb(YaF byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper f:=YzJ f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->YpT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem YhNi input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGZ isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydxg r Batch)).
- exact(Ydxi r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)signature_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxj r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfGa s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YGI s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yj6 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf2.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YfGY caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YZ3.
pose proof(Ydy3 r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(YeP _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcN s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yja a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yja a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfEW input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yja a(memory s a))Fits Own).
Qed.
End Qc1Q.
Module Qc1R.
Import QbBs.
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
Import Q8p Qf2 Qym Qko QGS QbBb QrX QEW QJy QKG QLd QqD Qys Qao QG QJ Qaq Qaf QN QT QY QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition pairing_helper f:=YzJ f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:forallb(fun r=>YTS isWB(Qf2.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable r:In r closed5 ->YpT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Ypf a s body ls.
Theorem YhNj input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf2.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFA input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf2.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YfGZ isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(YfEO r Batch)Room(okH5 _ _)(sok5 _)(YfEP)).
- exact(YfEQ r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isWB(Qf2.bodyof r)en nSB pairing_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfER r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YfGa s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFB input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfER r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydv s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qc1R.
Module Qc1S.
Import QbBs.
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
Import Q8B QfZ Qf2 QCy Qym QZj Q8p Qc1O Qc1P Qc1Q Qc1R QbBh QbBt QrX Qck Qag Qao QG QJ Qaq Qaf QN QT QY Qko Qcf QaP QaU QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:forallb(fun f=>memb f dispatch_cases)YeOd=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases f:YpT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YpT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yso _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev:Ynj(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem YhNk input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->let en:=set_locals ls(dec_clock caller)in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(YhR,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YJ _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YhR en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)as Preserve.
pose proof(YfEK en t r(Yja a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)YhR en p s Code Preserve At));exact Active. }
pose proof(YJ YhR en Code p s At)as Cs.
pose proof(Qcf.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YhNg input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YhNi input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YhNf input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YhNh input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(YhNj input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfG2 input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YfGb input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
End Qc1S.
Module Qc1T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT QY Qbn QfZ Qc1S Ql2 Qao Qag Qck.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbT6 f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:Ye8(Ymw YbT6)dispatch_cell_callee Yk8=true.
Proof. vm_compute;reflexivity. Qed.
Import QbBs.
Theorem YhNl input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yk8 mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->evaluate(Yk8,mid)=(r,last) ->YaZ r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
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
split.
*pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ynj(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YhNk input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y33 a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Qc1T.
Module Qc1U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdu QdC QG QJ Qaf QN QT QY QaU Qc1S Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam Qjr QZ Qc1T.
Local Opaque guestAst.
Import QbBs.
Theorem YhNm input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->Yl en ev 112=panSem.Word msg ->YiQ en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8X en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YYN en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YvA Yk8)(YD9 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yk8 mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YhNl input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qc1U.
Module Qc1V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT QiP QkC QQ QJ QN QG.
Open Scope N_scope.
Import Qcn QaG Qao Qaa Qab QkZ QaH QY QZ Qk2 Qc1U QbBs Qjr Qcl Qbu.
Local Opaque evaluate Yi guestAst.
Import QdS QbE QdZ.
Theorem YhNn input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->mapped head ->Ya7 head child rec ->YH child ->w2n rec+104<=w2n child ->YiQ head(Y8(memory head)child 112) ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Yae head child ->Yae last child.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run Buf.
apply(Yjs head last child);[exact(Yb6f(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)| |exact Buf].
intros off Off;unfold YnG in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(High:w2n child<=w2n(child+n2w off)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:Ye9 child rec(child+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(a:=(child+n2w off)%w)in*.
refine(proj2(Y2R head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbu.Y8(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qcl.Ybt head child 112). }
assert(Q:YiQ en msg)by(change(YiQ(Yj en)msg);now rewrite Frame).
refine(YhNm input ctxt s0 k en child msg a r t D(reached_trans _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*right;exists off;auto.
Qed.
End Qc1V.
Module Qc1W.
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
Import Qb8R Qc1J QPc Qbms QbTj Qc1K Qbfu QDp QHZ Qc1N Qsa Qas QT Ql3 QbW Qan QaF Qbj QaG Qfo Qzy QaE Qc1V QbFr Qos QdH Qyl QQ QaH Qbd Qac Qai Qbm QJ QaV QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_buffer op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YHb t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout.
destruct(Ygx4 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhNZ s t op Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhNb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeA pre en ev rec(eq_sym Data)Stack)as St.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Ar:child_arena en rec).
{ destruct Aen as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top0&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))). }
assert(Geo:YjY ev rec[])by(split;[exact Fr|split;[exact Sep|intros word0 I0;inversion I0]]).
destruct(YhNe input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b D Here(proj1(proj1 St))Aen Ar Geo(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte) (YnM pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch)as(entry&last&out&c&cr&Start&Fc&Placed&_&_&Gap&_& (Sc&_) &Body&Back&_&Quiet).
pose proof(path_mapped _ _ _ _ Men Start)as Me.
pose proof(reached_trans _ _ _ _ _ _ Here Start)as Src.
pose proof(Yfa3 input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body)as NewStack.
pose proof(YhNn input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body Placed)as NewBuf.
exists c,cr;exact(conj Fc(conj Gap(Ytt last mid c cr Back(conj NewStack NewBuf)))).
Qed.
End Qc1W.
Module Qc1X.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeT QbDu Qsa QT Qpl QU Qao Q61 QCS QFE QDc QbO1 QQ QaB QaZ QlW QN QaA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Section Rejection.
Context {F:Type}(ev rec:word 64).
Local Abbreviation W:=(fun x:state 64 F=>Yjo x ev rec).
Hypothesis Fr:YH ev.
Lemma YhNo(x z:state 64 F):mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(Q)as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbM _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9F entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YfQv x(set_locals(locals x)u)ev rec Fr G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Ykg List.In]in*;tauto.
Qed.
Lemma YhNp(s t:state 64 F)p: (p=YAc \/p=YCR) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=YgeO(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold YgeO in Run.
destruct(Ya2 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(Ys7 YfxW s m1 ev rec 1 None Ck M Fr Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(YdW _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya2 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YhNo d m2 M1(Ytt m1 d ev rec eq_refl Q1)Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya2 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YfQw m2 m3 ev rec _ _ W1 Fr Q2 St1)as Q3.
refine(Ytt u(YcU m1 u(strlit "empty"))ev rec eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YfQw m3 u ev rec _ _ W2 Fr Q3 Rest2).
- destruct(Ya2 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YfQw m3 m4 ev rec _ _ W2 Fr Q3 St2)as Q4.
exact(YfQx m4 u ev rec(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))Fr Q4 IfR).
Qed.
Lemma YhNq(s t:state 64 F)p ex: (p=YAc \/p=YCR) ->mapped s ->W s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfxW q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold YgeO;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBb _(Yn2 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(Ys7 YfxW s t ev rec 1 _(proj1 cr_checks)M Fr Q Push eq_refl).
Qed.
End Rejection.
End Qc1X.
Module Qc1Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbeU Qc1X Q3q QbDv Qsa QbHr QyV QT QU Qao QFI QCS QFE QDc QRN Qbn QQ Qbd Qac QJ Qab Qaj QN Qk4 Qar QcG.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Funds.
Context(f:decl 64) (h u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Context(rec:word 64).
Hypotheses(M:mapped h) (Exit:Yj t=Yj last) (Fr:YH ev) (Bu:Yjo u ev rec) (Bad:~Yjo t ev rec).
Lemma YhNr m r pay: (pay=cc_pay \/pay=YvO) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QFI.after_started,m)=(r,last) ->YaZ r ->YgeW f h u t ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybl en/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFC u en).
{ exact(Yfyb _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(Ytt u en ev rec En Bu)as Ben.
pose proof(proj1(proj1 Ben))as A.
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y4N _ _ _ Key Tail)as(value& ->).
pose proof(QFI.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YfQz en mid ev rec flag Me Fr Ben Gen Fail)as(_&Bmid).
exact(Ytt last t ev rec(f_equal Yx Exit) (Ys7 QFI.after_started m last ev rec 1 r started_tail_checked(YI _ _ _ _ Run Mu)Fr(Ytt mid m ev rec(f_equal Yx Frame)Bmid)Tail Flow)).
Qed.
Lemma YhNs pay ex: (pay=cc_pay \/pay=YvO) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) -> (forall en,reached body h Ybl en ->YZ en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybl en/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yj last=Yj mid).
{ destruct Pay as[->| ->];[exact(YfXo _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfY1 _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
apply Bad;exact(Ytt mid t ev rec(f_equal Yx(eq_trans Exit Frame)) (Yfe5 en mid ev rec ex(path_mapped _ _ _ _ M R)Fr(Ytt u en ev rec En Bu)Gen)).
Qed.
Lemma buffer_suffix reject pay r: (reject=YAc \/reject=YCR) ->(pay=cc_pay \/pay=YvO) ->let test:=If YAI reject pay in falls_through test=true ->reached body h(Seq test QFI.after_started)u ->evaluate(Seq test QFI.after_started,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached body h Ybl en ->YZ en) ->YgeW f h u t ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ytt last t ev rec(f_equal Yx Exit) (Ys7 QFI.after_started m last ev rec 1 r started_tail_checked(YI _ _ _ _ Test Mu)Fr(YhNp ev rec Fr u m reject Reject Mu Bu Test)Tail Fl)).
+exact(YhNr m r pay Pay Mu Reach Test Tail Fl).
- pose proof(YiD test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ytt last t ev rec(f_equal Yx Exit) (YhNq ev rec Fr u last reject ex Reject Mu Bu Test)).
+exfalso;exact(YhNs pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
End Qc1Y.
Module Qc1Z.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc1Y QbeS QbeU QPc QbWX QbyQ Q3q QbyX Q7H QPb QzT Qc1K QdA QFa QDp QHZ Qsa Qas QyV QT Qe0 QbW Qan Qao Qbo QaG Qfo QbE QaE QaU QFE QDc QRN Qbn Qml QaM QQ Qa9 Qai QJ QaV Qab Qaj QY QN QG Qay Qk4 Qd3 Qar.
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
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhNt head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo -> (forall pre u en mid val,evaluate(before_mark Yb5(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb5 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybl en ->YF en ev ->Yx en=Yx u ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFC u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->YHb mid) ->YHb t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb5(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhId head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhIp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(YgeM h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
exists ev,rec;exact(conj Fr(conj Gap(YhNa s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec LiveP))). }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhIg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(Yjo t ev rec))as[Tail|No].
{ exists ev,rec;auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybl en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybl,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Launch:YgeW f0 h u t ev r).
{ pose proof(Ytt pre u ev rec(eq_sym Data)(YhNa s bs pl rows n bo arr tx log buf address msg fence first lo pre ev rec LiveP))as Bu.
destruct Kind as[E|E];rewrite E in Arenas.
- rewrite E in Cut,At;destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No YCR YvO r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Shape Arenas).
- rewrite E in Cut,At;destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No YAc cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Shape Arenas). }
destruct Launch as(en&mid&val&Eq&Reach&Act&E&Call&Back&Args).
exact(Ydcc mid t Back(Push pre u en mid val Run(ex_intro _ target Path)Data Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qc1Z.
Module Qc1a.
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
Import QbdX Q19 QJm Qbg4 Qbg6 Qbdk QZ QT Qa2 QbW Qcl Qc5 Qaa QaiZ QbK Qao Qje Qbj QbN QaG QbE Quc QQ Qbz Qjv QgM Qxz Qp2 Qac QhM QJ Qab Qaj Qju Qk6 QN QdS QwY Qk4 Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNu(s t:S) (rec:word 64):Prop:=exists entry final child cr msg out,reached Ybl s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\ YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yae entry child/\ Yl entry child 112=panSem.Word msg/\YzG entry child cr msg.
Theorem YhNv(s t:S)ev rec tail root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YpB s ev rec ->Ygc1 false s t ev rec ->YBk s ->YhNu s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygcb Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7T en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygcc Ybl s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5A en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVs en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygcd en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YzG entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(YgiL s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfRZ en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YdZX en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(c&_&Ec&_&B).
rewrite Act in Ec;injection Ec as<-.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj _(conj Ptr Q)))))))))).
refine(Yjs opened entry child _ _ B).
- now rewrite Gentry.
- intros i I;unfold Yl;apply Above.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold YnG in I;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhNw(pre en mid:S)ev rec tail root stack:mapped en ->YZ en ->Yx en=Yx pre ->YH ev ->w2n rec+104<=w2n ev ->YaB pre ev rec ->YaH pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpB pre ev rec ->YBk en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YhNu en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(YeA pre en ev rec Data Stack)as St.
assert(L:YpB en ev rec).
{ unfold YpB,Yl;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YhNv en mid ev rec tail root stack C Nest M Arena Fr Sep St L(Ygc2 false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End Qc1a.
Module Qc1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbtZ Qbg6 QZ QT QdZ Qaa QbK QkZ Qao QaG QbE QQ Qac Qai QJ QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhNx input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->YzG s ev rec msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yae s ev ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yae t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run B.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(Yh9a input ctxt s0 k lower s t ev rec ret msg D M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run)as(A&C&_&Keep).
refine(conj A(conj C(Yjs s t ev(Yb6f(Yh guestFn_frame_start)s t _(proj1 Ms)eq_refl Run)_ B))).
intros off Off;unfold YnG in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(High:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:Ye9 ev rec(ev+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Keep(ev+n2w off)%w ltac:(lia) (or_intror High) (or_intror(ex_intro _ off(conj Off eq_refl)))Away).
Qed.
End Qc1b.
Module Qc1c.
Import Qno.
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
Import Qbdl Qb8R Qc1J QPc Qbms QbTj QbWX Q19 Qbdv QbTy Qc1Z Qbdt Qc1a Q7H QbcB Qc1b QPb Qbds QzT Qby0 Qbfw Qbg4 Qbfu Qbg8 QbyE QbYl QDp Qbdi Qro QHZ Qas QT QbW Qan QaF QbN QaG Qfo Qzy QaE QbJ Qos Qbn Qml QQ QaH Qbd Qac Qai Qcn QJ QaV Qab Qaj QY QN QG QdS Qay Qd3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhNy cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->Y3J start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> (exists e c,Ya7 t e c) ->YHb t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(Ygx4 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhNZ s t op Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YkA s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkN bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhNt s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Yka input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact E).
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(YPQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgiS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygcz s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygcx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgYR s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRw s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
pose proof(YhIL s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(YgcT s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:YZ en).
{ refine(Ywc input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeA pre en ev rec Same Stack)as St.
pose proof(YUl _ _ _ _ Up(YQG _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaH pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9k s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y6C pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y1V s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBk en).
{ refine(Y5E _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0k h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
destruct(YhNw pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as(entry&final&child&cr&cm&out&SiteF&Body&Back&Ev&Cur&Fc&LowC&GapC&PlacedC&Ptr&Mode).
pose proof(reached_trans _ _ _ _ _ _ Here SiteF)as RootF.
destruct(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D RootF(or_introl eq_refl))as(empty&Empty).
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ SiteF))as TimeF.
rewrite Body in TimeF;cbn[snd]in TimeF.
destruct(YhNx input ctxt s0 k lower entry final child cr out cm D M RootF(ex_intro _ empty Empty)Ev Cur Fc GapC LowC Ptr Mode U P TimeF Body PlacedC)as(V&C0&B).
destruct Post as(e&c&S0).
pose proof(Yrh t mid e c(eq_sym(eq_trans(End value Ret)Out))S0)as S1.
pose proof S1 as(A1&C1&_).
unfold YF in V,A1;rewrite(f_equal snd Back:globals mid=globals final),V in A1;injection A1 as<-.
rewrite(f_equal snd Back:globals mid=globals final),C0 in C1;injection C1 as<-.
exists child,cr;exact(conj Fc(conj GapC(conj S1(Yee final mid child Back B)))).
Qed.
End Qc1c.
Module Qc1d.
Import Qno.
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
Import QCi Qnd Qbc5 QB3 QXM Qbyj Qbyk Qb8R Qbym QbWX Qbbr Q7H QPb Qbcq QbgF Qbfu QFa QDp QbWT QbdT QRA Qas QT Qky QbW Qan QaF QbK Qao QaG Qfo Qzy QaE QaU Qos Q49 Qml QaM QQ QaH Qbd Qac Qai QJ Qab QY QN QG Qay Qa6 QdA Q19 Qbz QbN Qbn QzT Qui QbzI QbzJ Qd3 QbTj Qbms Qjl QbyE Qby2 QHZ Qc1K Qc1J.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNz(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB s ev rec ->YcC bs tx msg fence first s ev ->YpB s ev rec -> (exists tail root stack,YaH s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDm second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3m u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBT s pre ev rec ->Ye2 bs tx msg fence first pre ->Q pre ->evaluate(YbU,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygim en mid ev bs tx msg fence first o ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->YHb y.
Theorem YhO0 cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybd start pl ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhNz head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YHb t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygx4 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhNZ s t op Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YkA s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkN bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaZ result ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YkL s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhK1 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Yka input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YRt h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&_).
pose proof(YhIL s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY5 en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(YhIL s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
apply(Ydcc pre y Y);exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkL s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQG _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(Ygin en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qc1d.
Module Qc1e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qbc9 QW6 QXM QfX Qky QFI Qbn Qff Qab QaD Qbf8 QblX Qy3 QI2 QbYc QZ Qsu QaN QaI Qb9 Qam QbDs QQ QfO QuO QN QbDx Qa6 QblZ Qsa QbDu QdS QbK Qaj Qao QaG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition buffer_tail(s t:S)ev:=forall rec,YH ev ->Yjo s ev rec ->Yjo t ev rec.
Lemma YhO1(s t:S)ev:Yj t=Yj s ->buffer_tail s t ev.
Proof. intros Eq rec _;exact(Ytt s t ev rec(f_equal Yx Eq)). Qed.
Lemma YhO2(s t u:S)ev:buffer_tail s t ev ->buffer_tail t u ev ->buffer_tail s u ev.
Proof. intros A B rec Fr H;exact(B rec Fr(A rec Fr H)). Qed.
Lemma YhO3(s t:S)ev stmt fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaZ r ->buffer_tail s t ev.
Proof.
intros Check M Run Flow rec Fr Live;exact(Ys7 stmt s t ev rec fuel r Check M Fr Live Run Flow).
Qed.
Lemma YhO4(s t:S)ev r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->buffer_tail s t ev \/YgYI s t r.
Proof.
intros M Flow Run.
destruct(YgYJ _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s), (f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
assert(Check:Yeh(effect_function YcP 1)YfY9=true)by(vm_compute;reflexivity).
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
exact(YhO2 s u t ev(YhO1 _ _ _ Eq) (YhO2 u last t ev(YhO3 _ _ ev _ 1 _ Check Mu Rej Fl) (YhO1 _ _ _ Exit))).
Qed.
Lemma YhO5(u en mid t post last:S)ev r:mapped en ->YaZ r ->Y3m u en mid t r ->Yj mid=Yj last ->buffer_tail post last ev ->buffer_tail post t ev.
Proof.
intros M Flow[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)]E A.
- exact(YhO2 post last t ev A(YhO1 _ _ _(eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
assert(Mv:mapped v)by exact(YI _ _ _ _ Run M).
exact(YhO2 post last t ev A(YhO2 last v t ev(YhO1 last v ev E) (YhO2 v w t ev(YhO3 _ _ ev _ 1 _ started_tail_checked Mv Tail Flow) (YhO1 _ _ _ Exit)))).
Qed.
Local Example collision_shape:nonce_tail true=Seq(Yvo 184 "create_gas")(Seq Yqy YKe).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeY Yqy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhO6(s t:S)ev:evaluate(Yvo 184 "create_gas",s)=(None,t) ->buffer_tail s t ev.
Proof.
intros Run rec Fr X.
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Yvo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ybb(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBC[184] (YfH(strlit "ev")184) (Op asm.Add[Ybb(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)))as Keep.
destruct X as((V0&C&B0&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yl t ev j=Yl s ev j).
{ intros j J;unfold Yl;apply Keep;intro Eq;apply YdC in Eq;cbn[List.In]in J;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(Yjs s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yl;apply Keep;intro Eq;apply YdC in Eq;unfold YnG in J;change(dimword 64)with 18446744073709551616 in*;intuition lia.
Qed.
Theorem YhO7(s t:S)ev r:mapped s -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->buffer_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yvo 184 "create_gas",s)=(None,u) /\ evaluate(Yqy,u)=(None,v) /\evaluate(YKe,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaE(Yvo 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE Yqy _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YGX(Yvo 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGX _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
refine(YhO2 s u t ev(YhO6 _ _ ev A)(YhO2 u v t ev _ _)).
- intros rec Fr X;exact(YfQx u v ev rec Mu Fr X B).
- refine(YhO3 v t ev _ 2 _ reject_push_effect(YI _ _ _ _ B Mu)C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End Qc1e.
Module Qc1f.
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
Import QbcS QFV QW6 Qbye QGM Qbbt Q7H Qbmv QI2 Qas QU Qao Q61 QaE QQ Qac QJ Qab QY QN QbcC QzT QbzO Qbyf QbyD QbYc QblX QbDu QbzP Qc1e.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhO8 start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKA s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\buffer_tail v last ev) \/YhKC s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&Cv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZA ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
split;[exact L|].
refine(YhO2 v final last ev _(YhO1 _ _ _ Exit)).
intros c F0 S0;refine(YfQv v final ev c F0 G D B _ S0).
intros x Free;apply W;intros j J;apply Free;cbn[Ykg List.In]in*;tauto.
- right;exists u,stop.
destruct(YgYy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSK post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0s start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ2 v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YhIJ head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ M At)Cv(YhJ2 v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc1f.
Module Qc1g.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLN QCT QW6 Qbyo Qbkj Qbkk QzY Qy3 Qbyq Qbyr QNq Q7H QbgM QdA Qb3 QDp QbWT Qas QZ QT QU QbW Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN Qkl Qdf QG Qay QzT Qui QbzT QbzU QbrW Qd3 Qjl QbzV QEJ QJn QbE Qbu.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhO9(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Yae after ev/\Cat after/\ YuC bs pl rows n bo arr tx log builder msg fence first after/\ Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ Yn9 u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Yct bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhOA input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YhKJ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->exists hit,YhO9 start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Ce&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhKL s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)as(u&t&v&Cu&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhJI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygj3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfc u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t/\YrU u t bs tx msg).
{ refine(Yh5I input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v D M0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_&_&items&_&_&_&_&_&_& (prior& (rn&State) &Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct&Reads).
exists hit,u,after,stop,addr;split.
{ destruct(proj1(proj2 Lu))as(ptr&Name&Base&Len&Fit).
exists ptr;split.
- rewrite(f_equal globals E:globals after=globals t).
rewrite(YggK u t guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ M At)) (or_intror(or_intror eq_refl))Edit(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(KeepFields:forall i,i<=40 ->Y8(memory after)ev i=Y8(memory u)ev i).
{ intros i Small;unfold Y8;rewrite(f_equal memory E:memory after=memory t),High;[reflexivity|].
destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !KeepFields by lia;exact(conj Base(conj Len Fit)). }
split.
{ exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y4t bs pl rows n bo arr tx log builder msg fence first t after E(YhKM s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yef t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeA t after ev rec Data St)|].
split;[exact(YjO start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(YgsO s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QNq.YlS(Yj t)(Yj after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgV t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgL u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qc1g.
Module Qc1h.
Import QcY Qd1.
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
Import Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qbkj Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT QU Qaw Qhw QbW Qv8 Qan QaF Qaa QbK Qao QbN QaG Qfo QaE QaU QbEx Qcr Qbn QQ Qa9 Qbz Qbd Qac Qai QJ Qab QY QN Qdf QG Qay Qio QzT QbzE QbzK QbzL QbzM QbzO QbzP QbzR QbzS QbzT QbzW QbyD Qd3 Qjl QbzV QbyF QblX QblZ QbzX QHZ Qc1K Qc1J QbE Qc1d Qc1f Qc1e Qc1g.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOB(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YggX y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Yct bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycj after bs tx msg fence first ca ->YpB after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaH after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Yae after ev ->Q after ->Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->YHb y.
Theorem YhOC head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhOB head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhNz head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhNz.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJH s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhK5 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(Ygj1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YhO4 _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YhO5 u en mid y _ last ev r Me F Out Exit Reject)rec Fr(YhNa s bs pl rows n bo arr tx log buf address msg fence first lo _ ev rec LivePost)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgaB h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(Ygbk h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhKB s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhK8 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhO8 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&TailR)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YhO5 u en mid y v last ev r Me F Out Exit TailR)rec Fr(YhNa s bs pl rows n bo arr tx log buf address msg fence first lo v ev rec Lv)). }
assert(OriginKey:Yct bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhKG s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhKI s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhKK s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhOA s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Ba&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
exact( (YhO5 u en mid y after last ev r Me F Out Exit(YhO2 after stop last ev(YhO7 after stop ev o Ma Flow RunA) (YhO1 _ _ _ Final)))rec Fr(conj(proj1 St)Ba)). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU7 prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(YggZ _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Ba Stored Step ReadA Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YUl _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(Ygbq _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqs s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc1h.
Module Qc1i.
Import QcY Qd1.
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
Import QbfD Qbfp Qbyc Qbnf Qbyt QHA QbfW Qblx QzY QbWT Qhh Qbj QEJ QzQ QaV Qnl Qkl Qba Qbz8 QbzD QzT Qui Qd3 Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qbkj Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT QU QbW Qv8 Qan QaF Qaa QbK Qao QbN QaE QQ Qa9 Qbz Qac Qai QJ Qab QY QN Qdf QG Qay Qjl QbzY Qbwz QbTy Qcn QHZ Qc1K Qc1J QdS Qc1h.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOD(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfi z/\evaluate(Yfi,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yct bs tx msg fence first z sender/\Ycj z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaB a ev rec/\YaB z ev rec/\ YpB a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl z m 152=Yl z ev 168 ->Yl z m 160=Yl z ev 176 -> (exists e c,Ya7 last e c) ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->YHb last.
Theorem YhOE head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence -> (exists e c,Ya7 t e c) ->YhOD head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhOB head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhOB.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain PlacedA Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(Ygyl a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(Yggi a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygh2 en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ygui input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIw input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhJu head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(YghL a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(YggJ en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
apply(Ydcc z y E).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Ready)_))).
refine(Yjs a z ev _ _ PlacedA).
- rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros i I;unfold Yl;apply Hi;unfold YnG in I.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Ydcc last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yl;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yl;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(Yrh t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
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
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Contract]|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgL a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc1i.
Module Qc1j.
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
Import QCT Qbnd Qbne QHh Qbyu Qbff QHj Qbfe Qbkk QbWX Qxj QbgP Qb3 Qb5 Qab Qae Qar Qbfp Qbyc Qbnf Qbyt QbfW Qblx Qbkj QzY Q19 QdA QDp QbWT Qas QZ QT Qan QaF Qaa QbK Qao Qbj QaE QQ Qbz Qai QJ QaV QY QN QG Qba Qah QJM QzT Qby0 Qbz7 Qd3 QbzZ Qbza Qbzb QbyK Qbg6 Qui QaG Qnw QbJ Qc1K Qc1J QbE QdS Qc1i QaiZ Qc1b.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YhOF head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycr s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd boot pl ->Y3J boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhOD head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhOD.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YghB Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZz input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Mode:YzG entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(YdZX op opened ev(n2w 2)m _ Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(exists rec;rewrite Ge;exact Cz)Tag Msg Open)as(ch& [= <-] &_&_&B).
assert(Bentry:Yae entry child).
{ refine(Yjs opened entry child _ _ B).
- now rewrite G.
- intros i I;unfold Yl;apply Other;intros(j&SmallJ&OffEq);apply(f_equal w2n)in OffEq.
destruct Fc as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold YnG in I;rewrite !Yo in OffEq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YhNx input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call Bentry)as(Ef&Cf&Bfinal).
destruct Post as(e&c&S0).
pose proof S0 as(A1&C1&_).
unfold YF in Ef,A1;rewrite(f_equal snd End:globals last=globals final),Ef in A1;injection A1 as<-.
rewrite(f_equal snd End:globals last=globals final),Cf in C1;injection C1 as<-.
exists child,cr;exact(conj Fc(conj Gap(conj S0(Yee final last child End Bfinal)))).
Qed.
End Qc1j.
Module Qc1k.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qnd Qb8R QbTj QeQ QzT Qby0 Qc1W Qbfu QbbM QDp QbWT QHZ QT Qaw Qan FrameIterationWork Qa4 QbT QaG QbE Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qai QJ QY QN QG Qay Qd3.
Import Qab Qc1c QbWY QbWX QbTy QkL Qui Qc1j Qc1i Qc1h Qc1d.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhOG input ctxt s0 k lower sys cut x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->mapped head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y3J start pl ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut ->Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->YU9 start y ->YV2(dec_clock x)y ->forall e,YF y e ->Yae y e.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Bank(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End).
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Ycl head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yvk start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YpO _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(YjO _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
enough(Live:YHb u).
{ destruct(Ydcc u y End Live)as(c&rec0&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf. }
refine(YhO0 cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y8y msg tx x en eq_refl(proj1(proj2 G))) (Yog bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhOC head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Yka input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhOE head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Yka input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(Yrh y u ev rec(eq_sym End)St)))_).
refine(YhOF head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(YhNy cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(YpO _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8y msg tx x en eq_refl(proj1(proj2 G))) (Yog bs tx msg fence first x en eq_refl Ready) (YjO _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) (ex_intro _ ev(ex_intro _ rec(Yrh y u ev rec(eq_sym End)St))))as New.
destruct(Ydcc u y End New)as(c&rec0&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf. }
pose proof(Ydcc u y End(quiet_dispatch_buffer(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(YpO _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8y msg tx x en eq_refl(proj1(proj2 G))) (Yog bs tx msg fence first x en eq_refl Ready) (YjO _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)))as(c&rec&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf.
Qed.
End Switch.
End Qc1k.
