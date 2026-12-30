From Candidate Require Import ProofBatch0072 ProofBatch0130 ProofBatch0104 ProofBatch0054 ProofBatch0040 ProofBatch0076 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0002 ProofBatch0071 ProofBatch0047 ProofBatch0058 ProofBatch0011 ProofBatch0085 ProofBatch0068 ProofBatch0024 ProofBatch0067 ProofBatch0007 ProofBatch0074 ProofBatch0059 ProofBatch0046 ProofBatch0090 ProofBatch0051 ProofBatch0018 ProofBatch0079 ProofBatch0077 ProofBatch0057 ProofBatch0069 ProofBatch0070 ProofBatch0055 ProofBatch0115 ProofBatch0078 ProofBatch0103 ProofBatch0075 ProofBatch0105 ProofBatch0034 ProofBatch0080 ProofBatch0039 ProofBatch0093 ProofBatch0114 ProofBatch0001 ProofBatch0056 ProofBatch0049 ProofBatch0065 ProofBatch0013 ProofBatch0003 ProofBatch0025 ProofBatch0052 ProofBatch0083 ProofBatch0036 ProofBatch0021 ProofBatch0029 ProofBatch0012 ProofBatch0112 ProofBatch0126 ProofBatch0062 ProofBatch0020 ProofBatch0073 ProofBatch0063 ProofBatch0120 ProofBatch0129 ProofBatch0125 ProofBatch0043 ProofBatch0113 ProofBatch0044 ProofBatch0089 ProofBatch0111 ProofBatch0095 ProofBatch0014 ProofBatch0042 ProofBatch0123 ProofBatch0091 ProofBatch0084 ProofBatch0092 ProofBatch0121 ProofBatch0035 ProofBatch0004 ProofBatch0022 ProofBatch0127 ProofBatch0081 ProofBatch0066 ProofBatch0128 ProofBatch0082 ProofBatch0122 ProofBatch0100 ProofBatch0124 ProofBatch0094 ProofBatch0053 ProofBatch0009 ProofBatch0019 ProofBatch0041 ProofBatch0045 ProofBatch0026 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0064 ProofBatch0031 ProofBatch0118 ProofBatch0086 ProofBatch0088 ProofBatch0116 ProofBatch0087 ProofBatch0096 ProofBatch0098 ProofBatch0097 ProofBatch0005 ProofBatch0060 ProofBatch0101 ProofBatch0099 ProofBatch0102 ProofBatch0106 ProofBatch0108.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From InitE Require Parameters.
Module Qcb5.
Import Qkm Qcb3 QboW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboV QboS Qbd QboR QSn Qar QY QT Qag QU QbF QZ QDs QQ Qbs Qaq Qas QnQ Qaxl QaQ Qae Qa3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Theorem YihI {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(pieces:word 64->N->Prop):
(forall p k,Y8v cut st item p k ->pieces p k) ->mapped s ->YihE cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->YihE cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces.
Proof.
intros Incl M(Named&Size&Live&Loc&Gap&Order&Both)Early Late Gl Dom Byte Words.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yaw pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh2j s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yo in H;rewrite Gl in H.
destruct(Live h H)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
refine(YfL s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(Incl b len(or_introl J)))as(_&_&_&Of);unfold YV in Of;lia.
Qed.
Lemma YihJ {F}(s t:state 64 F)(bs cut buf:word 64)item:w2n bs<=w2n buf ->(forall b len,YZ item b len ->w2n cut+176<=w2n b ->YV buf 64 b len) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->scan_words s t bs cut item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a Seg L C;specialize(B b len Seg L);apply Keep;unfold YB in C;unfold YV in B;lia.
- intros h top P Q;unfold Yo in*;rewrite G,P in Q;now injection Q as<-.
Qed.
Theorem YihK {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret(pieces:word 64->N->Prop):
(forall p k,Y8v cut st item p k ->pieces p k) ->mapped s ->YihE cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->Yh6 s aw key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YihE cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces/\
scan_words s t bs cut item/\Yb9 pieces s t.
Proof.
intros Incl M(Named&Size&Live&Loc&Gap&Order&Both)D S I Tk K V Run.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yaw pieces).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(Q:Yeoc s tx YaF both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh2i s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF tab key(n2w 1)ret both pieces avoid(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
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
destruct(YoX s t h ret M P A Lim Run)as(_&u&Pu&_&Grow&_).
unfold Yo in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as<-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yar _ _(proj1 storage_index_global_closed)(Yi guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h&_&_&_&Ptr&A&Lim&_).
destruct(YoX s t h ret M Ptr A Lim Run)as(_&h0&P&_&Grow&Cap).
assert(h0=top)by(unfold Yo in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YfL s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(Incl b len(or_introl J)))WordAt).
Qed.
End Qcb5.
Module Qcb6.
Import Qkm QboV Qcb3 Qcb5 Qae.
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
Import QaA QcI QboO Qar QT Qag QU QbF Qbnq QQ QLz Qab Q2M QJ Qac QZa QeJ Qaq SiteTracker Qne QbNQ QcF.
Open Scope N_scope.
Local Abbreviation index_body:=(Yi guestFn_idx_start_storage).
Import Parameters.
Import QboP QboQ Q7c QeE Qbs QZ ProtectedGlobal Qb7K.
Import QboT QboU QboK QnK Qbq Qbd QY Qas QboW QboV QboX Qxz QiI QaR.
Theorem YihL {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>YihE cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item/\Yb9 pieces s u in(forall p k,Y8v cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ynq s tx addr ->Reserve s ->reached index_body s Ycq y ->Cache y.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yo u h).
{ intros u(_&_&_&_&_&_&_&h&_&_&_&_&_&_&H&_);eauto. }
assert(High:forall b len,YZ item b len ->w2n cut+176<=w2n b ->YV buf 64 b len).
{ destruct R0 as(_&_&_&_&_&Order&_).
intros b len S L;exact(proj2(proj2(proj2(Order b len(Incl b len(or_intror(conj S L))))))). }
assert(C:Cache s).
{ split;[exact R0|split;[|intros p k a J C0;reflexivity];exact(YihJ s s bs cut buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra&Wa&Ka)G D B W;split.
- exact(YihI cut a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl Ma Ra Before After G D B W).
- split.
2:{ intros p k z J C0;rewrite<- (Ka p k z J C0);apply W.
destruct Ra as(_&_&_&_&_&Order&_).
destruct(Order p k J)as(_&_&_&Apart).
unfold YV in Apart;unfold YB in C0;lia. }
exact(scan_words_trans s a b bs cut item(Ptr a Ra)Wa(YihJ a b bs cut buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh2f s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
assert(Base:forall u,Cache u ->Y7 u bs tx msg fence first owns).
{ intros u((_&_&_&_&_&_&R&_) &_).
exact(YdY u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u/\Ynq u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh2h s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(Yh1Z a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YLJ a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh1a a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YQ _ _ _ _ Ev Ma)(conj Ib(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YQ _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn en bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV en fin bs(Yx q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YQ _ _ _ _ Body Mu)Ez).
destruct(Yh1Z x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yx q))by(change(Yj(Yl u)bs 72=Word(Yx q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru&Wu&Ku).
destruct(YihK cut u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yx q)aw addr ret
pieces Incl Mu Ru D Cell Index T K V Body)as(Rz&Wz&Kz).
refine(conj Rz(conj(scan_words_trans s u z bs cut item(Ptr u Ru)Wu Wz)_)).
intros p k a J C0;exact(eq_trans(Kz p k a J C0)(Ku p k a J C0)).
Qed.
Theorem YihM {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>YihF cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item in
mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ynq s tx addr ->Reserve s ->reached index_body s Ycq y ->Cache y.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(YihL cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_(fun _ _ J=>J)M Key KB Before After Ix R0 At)as(R&W&_).
exact(conj R W).
Qed.
End Qcb6.
Module Qcb7.
Import Qkm Qcb6 Qcb3 Qcb5 Qae.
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
Import QaA QcI QboO Qar QT Qag QU QbF Qbnq QQ QLz Qab Q2M QJ Qac QZa QeJ Qaq SiteTracker Qne QbNQ QcF.
Open Scope N_scope.
Local Abbreviation index_body:=(Yi guestFn_idx_start_storage).
Import Parameters.
Import QboP QboQ Q7c QeE Qbs QZ ProtectedGlobal Qb7K.
Import QboT QboU QboK QnK Qbq Qbd QY Qas QboW QboV QboX Qxz QiI QaR.
Theorem YihN {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>YihE cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item/\Yb9 pieces s u in(forall p k,Y8v cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ynq s tx addr ->Reserve s ->reached index_body s(YhH true)y ->Cache y \/exists before last v,reached index_body s Ycq before/\Cache before/\
evaluate(Ycq,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
destruct(Yh2v s y addr(proj1 M)Key At)as(x&L&Cases).
destruct Cases as[E|(en&fin&before&last&rv&v&Entry&Addr&Run&Exit&At0&Ev&E)].
2:{ right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
exact(YihL cut s before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
pieces Incl M Key KB Before After Ix R0 At0). }
left.
pose(P:=fun u:state 64 F=>globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory u a=memory s a).
assert(Py:P y).
{ change(P(Yl y));rewrite E;change(P x).
refine(Yh2h s x buf P M KB _ _ _ L).
- intros a b Frame Pa;change(P(Yl b));rewrite Frame;exact Pa.
- intros p a b Piece Ma K Ev(G&D&B&W).
destruct(YLJ a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
refine(conj Loc(conj _(conj(eq_trans Dom D)(conj(eq_trans Byte B)_)))).
+rewrite<- G;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+intros z J;exact(eq_trans(Words z J)(W z J)).
- unfold P;repeat split;intros;reflexivity. }
destruct Py as(G&D&B&W).
split;[exact(YihI cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl M R0 Before After G D B W)|].
destruct R0 as(_&_&_&_&_&Order&_).
split.
- refine(YihJ s y bs cut buf item ltac:(lia)_ G D B W).
intros p k S L0;exact(proj2(proj2(proj2(Order p k(Incl p k(or_intror(conj S L0))))))).
- intros p k z J C;apply W;destruct(Order p k J)as(_&_&_&Apart).
unfold YV in Apart;unfold YB in C;lia.
Qed.
Theorem YihO {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>YihF cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u/\scan_words s u bs cut item in
mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ynq s tx addr ->Reserve s ->reached index_body s(YhH true)y ->Cache y \/exists before last v,reached index_body s Ycq before/\Cache before/\
evaluate(Ycq,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(YihN cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_(fun _ _ J=>J)M Key KB Before After Ix R0 At)as[(R&W&_)|(u&z&v&A& (R&W&_) &Run&E)].
- left;exact(conj R W).
- right;exists u,z,v;exact(conj A(conj(conj R W)(conj Run E))).
Qed.
End Qcb7.
Module Qcb8.
Import Qcb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboJ QbNb QbP Qar Qd8 Qep QdW QbF Qb9 QjH QiI Qn0 Qbh Qaq Qas Qkm Qaxn Qae Qcj.
Open Scope N_scope.
Import alignment.
Import QboV Qc9A QHb.
Theorem YihP {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop):
(forall p k,Y8v cut st item p k ->Y p k) ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->YihE cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Yh2R s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(Yhdd s dir X Y) /\YEb s h buf X/\Yaw X item/\Yaw(YZ st)item).
Proof.
intros Subset L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns.
pose proof(YdY s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh2N s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->YV b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YV in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YCc s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YV in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YV in*;lia.
- assert(oo=os)by(apply(Yhx s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yhx s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yhx s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YV in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(Subset p k(or_introl Seg)))|exact(proj2(proj2(proj2(Order p k(Subset p k(or_introl Seg)))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya8 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YV;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yu2 s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YRp s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(Ycw s h _ _ _ _ Rq Bq Wq b len S).
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(Subset p k(or_intror(conj Seg High)))).
Qed.
Theorem YihQ {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->YihF cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y8v cut st item in
Yh2R s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(Yhdd s dir X Y) /\YEb s h buf X/\Yaw X item/\Yaw(YZ st)item).
Proof.
exact(YihP cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y8v cut st item)(fun _ _ J=>J)).
Qed.
Lemma YihR {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop):
(forall p k,Y8v cut st item p k ->Y p k) ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->YihE cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->exists X,YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(Yhdd s dir X Y) /\
YEb s h buf X/\Yaw X item/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YV b len buf 64) /\
Yjy s bs tx msg owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b n,YZ ix b n ->X b n).
Proof.
intros Subset owns L PL B O A K F0 H R.
destruct(Yh2S s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H(YihP cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y Subset L PL B O A K F0 H R))as(X& (Reg&Live&Gap&_) &Bounds&Cover&_&Ic&_).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qcb8.
Module Qcb9.
Import Qxf QjH.
Import list.
Import pan_commonProps.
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
Import Qjp QbNb Qbd QbP Qar QY QboG Qb9 QgF Qn0 Qard QaxY Qaq Qas Qaz QbnX Qbni QaQ Qcb3 Qcao Qcb4 QHg Qcan Qae QaR.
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
Import QaA Qpp QbqE QboM Q7K QHn Qboe Qbof QeE Qar QA8 QT Qb7A QU QbF Qan QboE Qyz Qbnq Qa6 Qai QJ Qb9 QN QG Qvx QyD QsT Qcj QdX QcF Qcb8 QbnW QboJ.
Open Scope N_scope.
Theorem YihS {F}(cut:word 64)(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r st:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ydn en bs tx buf arr msg owns X ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yo en hp ->Yor en hp bo bo bs r ->Yg9 en ws bs pl cut X item ->Y4h cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
(forall p k,YdF cut item p k ->YMb buf tx packet p k) ->YihF cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yh2I en hp bs tx arr buf msg dir packet X(Yvq en sources)r item.
Proof.
intros owns Work(Lo&Hi)End L PL B0 O Floor Buf Tx0 H Ret(_&_&_&_&_&_&Loc&Owned) (HighPeer&_&Group)Bands Res.
assert(Reg:YdP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yh1A en bs dir packet X item)).
{ destruct Group as(Runtime&h&ps&rs&zs&os&fs&ix&P&D&Bl&Tr&G&Strong&Sep&Name&Width&Low&Ready&Apart&Scratch&Safe&Fl&Bound&Regions& (Heat&Own&Far) &Last).
split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Own|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_&E)|U];[now left|right].
exact(conj(Owned p k(conj J U))(Far p k(conj J U))). }
pose proof(Yh1B en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor ltac:(lia)H Ret)as Private.
pose proof(YihQ cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B0 O Buf Tx0 ltac:(lia)H Res)as((h&os&fs&warm&Ptr0&_&_&Bt&Tf&Fm&_&_&_&_&Bl&Tr&Wa&Gr&_) &top&ps&rs&zs&os0&fs0&ix&P&_&_&_&_&_&_&Name&_&_&Ready0&_&_&_&_&_&_& (_&Protect) &_).
assert(h=hp)by(unfold Yo in Ptr0,H;rewrite H in Ptr0;now injection Ptr0);subst hp.
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
destruct(Protect ix Name Ready0)as(_&_&Away&_).
destruct Ret as(_& (_&Field) &_&_&_&R&_).
destruct Res as(_&_&_&_&_&Order&_).
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n buf+64 ->forall p k,YZ item p k ->YV b len p k).
{ intros b len L0 U p k Seg;destruct(Loc p k Seg)as[(_&E)|High];[right;lia|].
pose proof(proj1(Bands p k(conj Seg High)));left;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yaw(YZ q)item).
{ intros q I b len p k S J;apply(Away b len p k);[do 7 right;exists os,fs,warm,q;exact(conj Bl(conj Tr(conj Wa(conj Gr(conj I S)))))|exact J]. }
right.
split.
{ destruct(YDQ _ _ _ 6%nat YaF Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj en bs 72=Word(Yx q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Ya8 en h h q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YBD _ _(Rows r I)). }
split;[intros b len p k(-> & ->)J;apply Band;[lia|lia|exact J]|split].
- intros b len p k[Peer|(h0&q&Ready&Slot&Seg)]Piece.
+destruct(Yh1C en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]];try solve[apply Band;[lia|lia|exact Piece]].
*apply(Away _ _ p k);[right;left;auto|exact Piece].
*apply(Away _ _ p k);[right;right;left;auto|exact Piece].
*apply(Away _ _ p k);[do 6 right;left;left;auto|exact Piece].
*apply(Rows q I _ _ p k);[left;auto|exact Piece].
+destruct(YDQ _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj en tx 32=Word(Yx src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya8 en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- split;[|exact Private].
intros b len Lower[Scope|[(-> & ->)|(h0&old&r72&fresh&Ptr&B&B72&T&Rd&Keep)]]p k Piece.
+destruct(Loc p k Piece)as[(_&E)|U];[right;lia|exact(proj1(HighPeer p k(conj Piece U))b len Scope)].
+apply Band;[lia|unfold Yc6;lia|exact Piece].
+assert(E:old++[r72]=os).
{ refine(Yhx en h0 h bs(block_rows++[YaF]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(Yhx en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q&I&Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
1:apply(Away _ _ p k);[right;left;auto|exact Piece].
refine(Rows q _ b len p k Seg Piece).
rewrite<-E,<-G;repeat rewrite in_app_iff in*;tauto.
Qed.
End Qcb9.
Module QcbA.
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
Import Qdh QaA QboZ Qboa Qpp QboI Qxf QboL Qboj Qc97 QboJ QbqB QbqC QbqE QbqF QOT QboM Qboc QboK QbqD Q7K QHn QOl Qbob QboV Qc9F Qboe Qc9D Qc9C QboY Qc9E QboW Qc8A Qbof Qbd QbP Qxz Qev QeE Qar QA8 QgV QY QT Qag Qb7A QU Qbnw QdW Qav QbF Qan Qaj QboE QboG Qyz Qbnq Qa7 QlU QQ Qarr Qa6 Qcz Qab Qai QvJ Q2M QJ QaV Qb8 Qac Qb9 Qcb2 Qcan Qcb4 Qcb7 Qcb3 Qcb5 QHg Qcao QL8 QeJ QjH Qard Qaa QHb QRu Qbh QaI QaxY QaR QN Qaq Qas QG Qne Qaz Qvx QbNT Qaxu Qaxw Qkm QyD Qaxn QsT Qars QfJ Qae Qa3 Qcp Qcj QdX Qad QcF Qcb9 Qcb6 Qcb8 Qboh.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Theorem YihT(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Ydn en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Ynq en tx addr) ->Yj2 en bs tx buf arr ->YlX en bs bo buf(Ydp sources) ->YkB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YmA en msg ->Yg9 en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,YdF cut item p len ->YMb buf tx packet p len) ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Y4h cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Yh3C start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgR pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh37 input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(YihG cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(YwI en ws bs pl cut X(YdF cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbX en hp ws item).
{ refine(YXb en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(YihS cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st
Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
assert(Marked:forall u,reached index_body en Ycq u ->exists h,Yo u h/\YbX u h ws item/\
Yh2R u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yaw Y item)).
{ intros u Hit.
destruct(YihM cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh5n en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yal _ _(proj1 decoder_keeps_ws)index_body en Ycq u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(YihQ cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q N Q;exact(proj1(proj2(proj2(Protect q N Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
destruct(Yh2S u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu Regions)as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(Ykk input ctxt s0 k sys Ycq u D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YF7 input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(YihO cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yh2S u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu(YihQ cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here))as(Y& (_&Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(Yh2S before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Ptr(YihQ cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before))as(Y& (_&Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh2z before top Y b len ->Y b len \/YZ st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya8 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
exists Y;refine(Yh30 input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(YgR pl bo)D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yhi before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YF7 input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
refine(YF7 input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh3H u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End QcbA.
Module QcbB.
Import Qcb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboJ QbNb QbP Qar Qd8 Qep QdW QbF Qb9 QjH QiI Qn0 Qbh Qaq Qas Qkm Qaxn Qae Qcj.
Open Scope N_scope.
Import alignment.
Import QboV Qc9A QHb Qcb8.
Definition YQm(cut:word 64)st item(extra:word 64->N->Prop)p k:=Y8v cut st item p k \/extra p k.
 
Definition YihU {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:=YihE cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(YQm cut st item extra) /\
Yaw extra st/\Yaw extra item/\
(forall p k,extra p k ->w2n buf+64<=w2n p/\w2n p+k<=w2n tx).
Lemma YihV {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YQm cut st item extra in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->YihU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(Yhdd s dir X Y) /\
YEb s h buf X/\Yaw X item/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YV b len buf 64) /\
Yjy s bs tx msg owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b n,YZ ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H(Res&St&Cache&Band).
destruct(YihR cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y(fun _ _ J=>or_introl J)L PL B O A K F0 H Res)as(X& (Rt&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Read&Shield) &Last) & (r&Named&Size&Live&Gap) &Away&Bounds&Cover&Ic).
destruct Res as(Nst&_&Sready&_).
assert(r=st).
{ refine(Ya8 s h h r st(YaQ _ _ _ Live)
(YaQ _ _ _(Sready h H))_);rewrite Nst in Named;now injection Named. }
subst r.
exists(fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l[[J|J]|J]S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l[J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+intros p k[J|J];[exact(Bounds p k J)|].
destruct Rt as(top&_&_&_&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(top=h)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k(or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+split.
*intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p&k&J&C).
exists p,k;exact(conj(or_introl J)C).
*intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End QcbB.
Module QcbC.
Import QcbB Qcb3 Qcb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8D QOT Qfo QNc QsT Qbp3 QIk QAM.
Import Qc98 Qc99 Qb6X QdW QboV Qkm QHb Qad QQ Qb4S Qa3 Qcj Qb9.
Import list.
Import Qc9A Qc9B Qb4R Qxz Qab QU Qaa Qev QG QJ Qag Qb6D Qb7A QcF.
Import SourceSemantics.
Open Scope N_scope.
Theorem YihW {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h ws st item ret extra:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhH true)s ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->YihU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->YbX s h ws item ->evaluate(YhH true,s)=(Some(panSem.Return ret),t) ->exists next,YihU cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra/\Yb9 extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YihV cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)as(X&Adds&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as((Nst&Size&Live&Loc&Apart&Order&_) &St&CacheGap&Band).
assert(ix=st)by(apply(Ya8 s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yo in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:Yetk st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(Yetm initial(YhH true)s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&NextGap&Addr&Orig) &Kept).
assert(Origin:forall p k,YZ next p k ->YZ st p k \/
(88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yezy s t h top(YZ st)st next H Ptr Ready Addr Orig(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a(Adds p k J)C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l(or_introl(Adds p k J))S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yo in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(Yeto s h item Rd q l S)Fresh).
+split.
*intros p k[[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold YV;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(Yhde s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X(YQm cut st item extra)(YQm cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6D.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End QcbC.
Module QcbD.
Import QcbB Qcb3 Qcb8.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QboZ QbP Qxz Qar Qcs QT Qag Qav QbF Qan Qaj QfX QQ Qcz Qab Qai Q2M Qao QJ Qac Qcn Qaa Qaq Qas QG Qaqh Qb9F Qars Qae Qad.
Open Scope N_scope.
Import QbNT Qb8 Qaxl QbnV Qpp Qxf QbT1 Qb7A Qa3 QbNb QcF.
Import Qc9B Qc9A QboV Qboj QbqD Qboa Qkm.
Theorem YihX(cut:word 64)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yba start ws ->YbX s hp ws item ->Yg9 s ws bs pl cut X item ->YihU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YihU cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra/\
YbX t top ws next/\Yg9 t ws bs pl cut(YgY s t X)next/\Yb9 extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(YihV cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)as(Y&Adds&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as((Named&Size&Live&Loc&Gap&Order&_) &St&CacheGap&Band).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YwI s ws bs pl cut X(YdF cut item)item Data(fun p l J _=>J))as Exact.
destruct(Yh5o input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
assert(Keep:Yb9 Y s t).
{ pose proof(YF7 input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf5T input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a(Adds p len J)C)]].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwI t ws bs pl cut _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_&_&From&_)].
- exact(CacheGap p len c l J(proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_&_&End&_);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yo in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_introl(or_intror Old))).
*pose proof(From hp H);unfold YV;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yhde s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y(YQm cut st item extra)(YQm cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
*intros key In;pose proof ProofBatch0104.Qboa.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*intros p l[[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QcbD.
Module QcbE.
Import QcbC QcbD QcbB Qkm Qcb7 Qcb5 Qcb3 Qcb2 Qxf.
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
Import Qpp Qboj QbqB QbqC QbqD QboV QboY QboW QeE QT Qag Qb7A QU Qav Qan Qaj Qbnq QlU QQ Qab Qai Q2M QJ QaV Qb8 Qac Qaa QN Qaq Qas QG Qne Qaxu Qaxn Qae QdX QcF.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Import Qc8A Qc97 Qc9C Qc9D.
Theorem YihY {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:mapped s ->YihU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->YihU cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M(R&Other)A B G D E Keep.
split;[|exact Other].
exact(YihI cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(YQm cut st item extra)(fun _ _ J=>or_introl J)M R A B G D E Keep).
Qed.
Theorem YihZ(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->aligned 3 buf ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ynq en tx addr ->YihU cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->Yg9 en ws bs pl cut X item ->Yo en hp ->YbX en hp ws item ->w2n ws+40<=w2n bs ->Yba start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->exists next st',Yg9 t ws bs pl cut(YgY en t X)next/\
YihU cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra/\Yb9 extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx(R&Static)Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yae _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Clear:forall p l,YdF cut item p l ->YV buf 64 p l).
{ destruct R as(_&_&_&_&_&Order&_).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(Yhda en addr buf Me ltac:(pose proof(w2n_lt tx);lia)t rv Key KB Run)as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(YihD en t ws bs pl cut X item buf L ltac:(lia)Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(YwI t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom&Byte&Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold YB in C;lia. }
exact(YihY cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra
Me(conj R Static)ltac:(lia)K Gl Dom Byte Keep).
- pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs cut item ->Yg9 z ws bs pl cut X item/\YbX z h ws item).
{ intros p z h Site H Words.
refine(Yh5n en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yal _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(YihN cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(YQm cut st item extra)(fun _ _ J=>or_introl J)Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words&K1)|(before&mid&val&Seen& (R1&Words&K1) &Mark&Exit)];pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YZ st b len ->w2n bs<=w2n b/\YV buf 64 b len)by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(YihC start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)ltac:(lia)Clear
Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
destruct(YihW cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra
M Base Root L PL B O A K F0 H Low Align LocalK(conj R1 Static)CacheU Ev)as(st' &New&K2).
exists item,st';split.
{ refine(YO9 last t ws bs pl cut _ item L E _).
exact(YwI last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(YihY cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaO _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YihX cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra
Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB(conj R1 Static)Mark ltac:(lia))as(top&next&P&Al' &Grow&Rmid&WC&DM&Km).
assert(ClearNext:forall p l,YdF cut next p l ->YV buf 64 p l).
{ destruct(proj1 Rmid)as(_&_&_&_&_&OrderM&_).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof(proj1 Rmid)as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(YihY cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra(YQ _ _ _ _ Mark(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(YihC start u last top buf rv bs cut st ws pl(YgY before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)ltac:(lia)ClearNext
Align LocalK(YO9 mid u ws bs pl cut _ next L Exit DM)(YwO mid u top ws next Exit WC)Name' Size(Qaxn.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
destruct(YihW cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra
M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(YwO mid u top ws next Exit WC)Ev)as(st' &New&K2).
exists next,st';split.
{ refine(YO9 last t ws bs pl cut _ next L E _).
refine(YwI last ws bs pl cut _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yo(Yl last)q);rewrite<-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
change(memory(Yl u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite(Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(YihY cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QcbE.
Module QcbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8B Qc8C Qdh QBn QjH Qae Qep Qaq QkS Qez QtL Qd8.
Open Scope N_scope.
 
Lemma Yiha {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns other(lefts rights:word 64->N->Prop):let Guard:=fun area:word 64->N->Prop=>fun _:word 64=>fun ps rs zs=>forall p l,area p l ->Ycx ps rs zs p l in
YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Guard lefts) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first other(Guard rights) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Guard(fun p k=>lefts p k \/rights p k)).
Proof.
intros Guard(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &Less) &IX)
(_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yo in A,H;rewrite A in H;now injection H);subst h.
pose proof(Yhaw s hp dir parts b records t zones y D Dir)as Joint.
pose proof(Yhat parts b records t zones y)as Both.
assert(Ret:forall p l,Ycx parts records zones p l ->Ycx(joined_parts parts b)(Yhar records t)(Yhan zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(Yhar records t),(Yhan zones y),old,fresh,index].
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
+intros p k[L|R];[exact(Ret _ _(Less p k L))|apply Both;right;exact(More p k R)].
Qed.
End QcbF.
Module QSQ.
Import Qcb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboJ QbNb QbP Qar Qd8 Qep QdW QbF Qb9 QjH QiI Qn0 Qbh Qaq Qas Qkm Qaxn Qae Qcj.
Open Scope N_scope.
Import alignment.
Import QboV Qc9A QHb Qcb8.
Import QcbF QcbB Qfo Q2P QaR.
Definition Yihb {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)item(extra:word 64->N->Prop) :=YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra(fun _ ps rs zs=>forall p l,extra p l ->Ycx ps rs zs p l) /\
(forall flag h r,Yo s h ->FLOOKUP(globals s)(Yag flag)=Some(ValWord(Yx r)) ->YaB s h r ->Yaw extra r) /\
Yaw extra item/\
(forall p k,extra p k ->w2n buf+64<=w2n p/\w2n p+k<=w2n tx).
Lemma Yihc {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:w2n arr+128<=w2n buf ->YihF cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yihb s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->YihU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low(Name&Size&Live&Loc&Gap&Order&Reg) (Watch&Index&Cache&Band).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Y8v cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun _ ps rs zs=>forall p l,Y p l ->Ycx ps rs zs p l)).
{ destruct Reg as(T&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&TF&FM&_).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k[J|J];[exact(Order p k J)|specialize(Band p k J);unfold YV;lia].
- split.
+refine(Yej s bs tx msg fence first _ _(YqH s bs tx msg fence first both extra(proj1 Reg)(proj1 Watch))_).
intros p k[J|[J|J]];[left;now left|left;now right|now right].
+destruct(Yiha s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)as(_&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect) &IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_&h0&_&_&_&_&_&_&H0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&Apart) &_).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l[S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End QSQ.
Module QcbG.
Import Qcb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboJ QbNb QbP Qar Qd8 Qep QdW QbF Qb9 QjH QiI Qn0 Qbh Qaq Qas Qkm Qaxn Qae Qcj.
Open Scope N_scope.
Import alignment.
Import QboV Qc9A QHb Qcb8.
Import QcbF QcbB Qfo Q2P QaR.
Import QSQ.
Lemma Yihd {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:YihU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->YihF cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\
Yihb s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros((Name&Size&Live&Loc&Gap&Order&Rt&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX) &St&Cache&Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj(fun p k S=>Order p k(or_introl S))_)))))).
split.
+refine(Yej s bs tx msg fence first _ _ Rt _).
intros p k[S|S];[now left|right;now left].
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
*intros p k A;exact(Protect p k(or_introl A)).
*intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+exact(Yej s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
*assert(r=st).
{ apply(Ya8 s hp hp r st(YaQ s hp r Ready)
(YaQ s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
*intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End QcbG.
Module QS2.
Import Qcb3 Qcao QcbE QSQ QcbG Qkm Qcb4 QHg Qcan Qae QaR.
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
Import QaA Qpp QbqE QboM Q7K QHn Qboe Qbof QeE Qar QA8 QT Qb7A QU QbF Qan QboE Qyz Qbnq Qa6 Qai QJ Qb9 QN QG Qvx QyD QsT Qcj QdX QcF.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qc9E Qc9F QbqF QboV QOT Qxf Qboj QOl.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Definition Yihe {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg9 s ws bs pl cut X item/\
((forall p k,YdF cut item p k ->YMb buf tx packet p k) /\
Yigf mid ws bs pl cut tx item) /\
Y4h cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\
Yihb s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Theorem Yihf(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Ydn en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Ynq en tx addr) ->Yj2 en bs tx buf arr ->YlX en bs bo buf(Ydp sources) ->YkB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YmA en msg ->Yg9 en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,YdF cut item p len ->YMb buf tx packet p len) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Y4h cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->YkB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)
(YgY en t X) ->forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->Yigf mid ws bs pl cut tx item ->Yihb en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->Yb9 extra en t/\
Yihe cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY en t X)sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YVg en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh37 input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(YihG cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(YwI en ws bs pl cut X(YdF cut item)item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbX en hp ws item).
{ refine(YXb en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yihc cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(YihZ cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdF cut item)ws item st addr hp rv t extra Above Below
D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next&st' &Result&Returned&Keep).
split;[exact Keep|].
destruct(Yihd cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New&PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(YwI t ws bs pl cut _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(Yigd en t ws bs pl cut item next hp buf tx packet
H(proj2 Bounds)K(proj1 Bounds)Band Result)as(_&_&_&_&_&_&_&NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_&_&_&_&_&_&_&Origin).
destruct(Origin p width0 High)as[J|(_&_&Fresh&_)].
+exact(FromMid original Seed p width0 J Early).
+pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(YihH cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QS2.
Module QcbH.
Import Qc8D QS2 QSQ QHg Qcan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QOl Qfo QRu QWM Qcj Qvx Qkm QCs QaI QsT.
 
Import Qc8n Qcao Qboj Qb9.
Lemma Yihg {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u extra=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
Yihe cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->YkB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s(fun h a b c=>YlE X s dir packet h a b c/\
forall p k,extra p k ->Ycx a b c p k) ->Reg t(fun h a b c=>YlE X t dir packet h a b c/\
forall p k,extra p k ->Ycx a b c p k)) ->Yihe cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg(L&w&item&W&Data&Clear& (Peer&Rt&C) & (Watch&IndexGap&Cache&Band)) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yo s h ->forall p l,YdF cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:Yihb t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
{ split;[|split;[|exact(conj Cache Band)]].
- assert(Old:Reg s(fun _ a b c=>forall p l,watched p l ->Ycx a b c p l)).
{ split;[exact(proj1 Initial)|exact(proj2 Watch)]. }
assert(Max:forall h,Yo s h ->forall p l,watched p l ->w2n p+l<=w2n h).
{ destruct(proj1 Watch)as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Post watched Max(Yhax s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X watched Initial Old))as(_&hp&parts&records&zones&old&fresh&ix&H&B0&C0&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_&Protect) &IX).
split;[exact(Yhcs s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)(proj1 Watch)Work Grow D B Keep)|].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX).
- destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros flag top r P N0 R;rewrite Name in N0;destruct flag.
+rewrite Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YFX s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap true hp st H Nx Rst).
+rewrite Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YFX s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap false hp ix H Nm Ready). }
split;[exact L|exists w,item;split;[exact W|split]].
- refine(Yh3L s t w bs pl cut X item L D B Keep _ Data).
destruct Work as(_&_&Prefix&_).
intros a A E;apply(Keep _ _ a Prefix);unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact Clear|split;[split|exact Carry]];[|exact(conj(Yhcs s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YFX s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YFX s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End QcbH.
Module QcbI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QZa QjH Qep.
 
Lemma Yihh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64->N->Prop):Yl t=Yl s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>forall p l,extra p l ->Ycx parts records zones p l) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>forall p l,extra p l ->Ycx parts records zones p l).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)].
assert(Move:forall h reg rs,Yc1 s h reg rs ->Yc1 t h reg rs).
{ intros h reg rs G;eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAN _ _ _ _ _ _) /\ _=>split;[|exact SlabE]end.
all:try match goal with|- _/\ YAN _ _ _ _ _ _=>split;[exact Packet|eapply Yeb8;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yuc s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
Import QcbH QS2 QSQ.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qpp Qxf QOT QOl Qc8n QbP Qev Qar QkB Qep Qm0 Qhz QtL QY QU QrI QbF QZ QiG QboG Qyz QaX QQ QiV Qfn QaK Qbr Qab Qpr Qaf QJ Qac QiL Q75 QBn QeJ QjH QBG Qc0 Qb32 Qbh QaI QaR Qys Qas QG Qvx Qkm QK9 Qae Qbo QE4 QtD Qb33 Qaus QHg Qc8l.
Open Scope N_scope.
Lemma Yihi {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:Yl t=Yl s ->Yihe cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->Yihe cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros E(L&w&item&W&Data&Band& (Peer&Rt&Reg) &Watch&Index&Cache&Bounds).
split;[exact L|exists w,item;split;[exact W|split;[exact(YO9 s t w bs pl cut X item L E Data)|]]].
split;[exact Band|split].
2:{ split;[exact(Yihh s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first watched watched E Watch)|].
split;[|exact(conj Cache Bounds)].
intros flag h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yag flag)=Some(ValWord(Yx ix)))in Name.
change(YaB(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(Index flag h ix Pt Name R). }
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(Yvq(Yl t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yo(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx ix)))in Name.
change(YaB(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(YuU s t bs tx msg fence first _ E Rt)|].
exact(Yhcp s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X(YdF cut item)E Reg).
Qed.
Definition Yihj {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=forall mid sources watched,Yihe cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->Yihe cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Lemma Yihk {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u(extra:word 64->N->Prop)=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlE X u dir packet h a b c/\
forall p k,extra p k ->Ycx a b c p k)in
YkB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->
(forall extra:word 64->N->Prop,(forall h,Yo s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s extra ->
(forall h p,Yo s h ->Yo t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\
Reg t extra) ->Yihj cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_&ws&item&_&_&_& (_&Rt&C) &_).
assert(Bounds:forall h,Yo s h ->forall p l,YdF cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(Yihg cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched
Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QcbI.
Module QUp.
Import QcbI QS2 QBa.
 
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
Import QaA QTT QHn Qc8m Qbd QbP QeE Qc3w Qar Qjw Qaxh QA8 QgV QY QT Qag Qb7A QU Qav QbF Qan QZ QIM Qaj QgT QfG Qx2 Qb69 QDs Qc47 Qc3x Qc48 QboE QboG Qc49 Qyz Qbnq QQ QmA Qa9 Qc4T Qai QdB Qbs Qaf QJ QaV Qac Qb9 QcbI QHg QgF QjH Qn0 Qard Qew Qay3 Qaa QaI QN Qaq Qas QG QAx Qaz Qvx Qc4F Qaxi Qaxw Qkm QyD QboF Qaxn Qc4A QbpJ Qc4C Qu4 QsT Qc4B QwU Qc4D Qc8s QlZ Qc8q Qc4W Qr7 QsS Qae Qcj.
Open Scope N_scope.
Definition Yihl {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources(watched:word 64->N->Prop) :=Yihe cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\
(forall p k,watched p k ->X p k) /\Yb9 watched scan u.
Theorem Yihm {F}(cut:word 64)(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb9 X u v ->Tables X u ->Tables X v ->Ydn u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yihj cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbJ scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->YfA owns lo bs arr buf a) ->
(forall inner x s X key slot,reached YbJ scan Ygm inner ->Inv inner ->reached Ygm inner Yit x ->Inv x ->reached Yit x(Yi guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydn s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yb6 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yh(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbJ scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynq s tx a) ->Inv t) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y3m u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yzv u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnT u v msg E Sep).
- exact(conj(Yvr baseline u v tx wanted Obs(YHf u v tx wanted E))(YDG scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbJ scan Ygm inner ->Inv(Yl inner) ->YFD Ygm inner Inv Ygm).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh4Y initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhUv inner Inv(YP _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Ywh,YeNx in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh4X scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qaxw.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhUs initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qaxi.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YePB initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhUt initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhUq s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\Yh6 s outer key)by(exists outer;auto).
destruct(YhUo initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc47.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yar _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yihj cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yihk cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcq initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvr baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIs scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhUp initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc48.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yar _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yihj cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yihk cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcr initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvr baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIs scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YhUr initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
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
Theorem Yihn(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>YhN u hp sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\Yihl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbJ scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yh(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbJ scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynq s tx a) ->Inv t) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(Yihm cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YS3 u v hp sources X E R)|split;[exact(YWd u v bs bo buf _ E P)|split;[exact(conj(YhdA scan u v bs tx sources E St)(YE5 scan u v bs tx Mark(YLZ u v bs tx E)))|]]].
split;[intro Seed;exact(Yh5r u v msg E(Hdr Seed))|split;[exact(conj(Yihi cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Ynp u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YMe u v bs tx buf arr E Q)|split;[exact(YpT u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgJJ u v hp sources X R D B W)|split].
+refine(YhUe u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YE5 scan u v bs tx Mark _).
exact(YiPF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))
(proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhd9 scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh5u u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhcx u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhVG u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf1h u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhVF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YB in G.
rewrite(W _ _ y Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhUz initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yh(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
 
 
Theorem Yiho(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\Yihl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals sys)YbC=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbJ scan(Yi guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydn s bs tx buf arr msg owns X ->Yihl cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->Yihl cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources watched) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(Yihn cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)YbC=Some(ValWord buf))by(rewrite(YVW sys s _(YP _ _(proj1 M)_ _ Sys)(Yn _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaO _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh2H s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yc6(YE bs)arr).
set(extra:=fun b len=>(Ydp sources b len \/YQg bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaR s bs)(block_rows++[YaF])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybd s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yhx s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->Yor s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YV b len buf 64) /\Yaw extra r/\Yaw extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya8 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yx r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc6;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc6;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YRp s hu ix Ready c w Sg)as Up;left;unfold Yc6;lia. }
destruct(Yh2J input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgJK s t hp0 sources X(YgY s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh28 t bs bo buf extra(Ydp sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh2F s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YB,Yc6;lia. }
assert(WyT:forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YB in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YB tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Yb9(YQg bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVg t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YgY s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaR t bs)block_rows os0).
{ apply(Y33 s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh2D);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybd t hpt r).
{ intros r I;apply(Yh2E s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeZ t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YsJ t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya8 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yx r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YE5 scan s t bs tx Mark _).
exact(YiPE input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqK scan t bs tx sources).
{ refine(Yhd8 scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Yby scan msg ->YmA t msg).
{ intro Seed.
refine(Yh3B s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh5t s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcG bentry bs ->YcG t bs).
{ intro InitialIndex.
pose proof(Yhcz input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(YgY s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvr baseline s t tx wanted Obs Observed)(YIs scan s t _ _ tx Snap E Outer))).
Qed.
End QUp.
Module QVT.
Import QSQ Qfo Qkm Qas QBa.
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
Import QaA QHn Qboh QeE Qar QA8 QgV QT Qag QbF Qan QIM Qaj QgT QfG Qx2 Qyz QQ Qa6 QmA Qai Qaf QJ QcbA QS2 QUp QHg Qaa QN Qaq QG QAx Qne Qaz Qvx Qaxw Qu4 QsT QwU QfJ QdX.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Theorem Yihp(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let wanted:=YgR pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\Yihl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals sys)YbC=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yby scan msg ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
refine(Yiho cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
intros u X Hit Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as ToMid.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
destruct(YeOm start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)YbJ scan _ _(YP _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh3D start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(YihT cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(Yihf cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
Theorem Yihq(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let wanted:=YgR pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\Y4i cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals sys)YbC=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yby scan msg ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
pose proof(Yihp cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo(fun _ _=>False)D Sys At U Pair Key)as Step.
assert(Start:Inv scan)by exact Entry.
destruct Start as(((X&Ts&Work&Rows&Peers&Marks&Hdr& (L&w&item&W&Data&Band&High) &Rest) &Sep) &Obs).
specialize(Step ltac:(split;[split;[exists X|exact Sep]|exact Obs];refine(conj Ts(conj Work(conj Rows(conj Peers(conj Marks(conj Hdr(conj _ Rest)))))));split;[|split;[intros p k0 J;contradiction|intros p k0 a J;contradiction]];split;[exact L|exists w,item];refine(conj W(conj Data(conj Band(conj High _))));split;[|split;[intros flag h r P N R b l c m J;contradiction|split;[intros b l c m J;contradiction|intros b l J;contradiction]]];destruct High as(_&Rt&_&hp&parts&records&zones&old&fresh&ix&H&B&C&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_) &IX);split;[exact(Yej scan bs tx msg fence first _ _ Rt(fun _ _ A=>False_rect _ A))|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]);split;[split;[exact Heat|intros p l A;contradiction]|exact IX])Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut).
destruct Step as(((Y&Ty&Wy&Ry&Py&My&Hy& ((Ly&wy&next&World&Dy&By&HighY&_) &_) &RestY) &SepY) &ObsY).
split;[split;[exists Y|exact SepY]|exact ObsY].
refine(conj Ty(conj Wy(conj Ry(conj Py(conj My(conj Hy(conj _ RestY))))))).
split;[exact Ly|exists wy,next;exact(conj World(conj Dy(conj By HighY)))].
Qed.
End QVT.
Module QYc.
Import QBa Qac.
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
Import QaA QHn Qboh QeE Qar QA8 QgV QT Qag QbF Qan QIM Qaj QgT QfG Qx2 Qyz QQ Qa6 QmA Qai Qaf QJ QcbA QUp QHg Qaa QN Qaq QG QAx Qne Qaz Qvx Qaxw Qu4 QsT QwU QfJ QdX QVT QGx Qcan Qpp Qboj QbNb.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Theorem Yihr input ctxt s0 k sys scan last final ws baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let cut:=Ydz arr in
let wanted:=YgR pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\Y4i cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals sys)YbC=Some(ValWord buf) ->Inv scan ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->Yak bs tx ->w2n(YE bs)+52<=w2n bo ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yby scan msg ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->Inv last/\exists next,Yg9 final ws bs(n2w 88)cut(fun p k=>YV p k packet 96)next.
Proof.
intros D start Sys At U Pair cut wanted owns Tables Inv Key Entry Floor BoArr ArrBuf BufTx Al Selected Directory Ord KeyBo Nib SP PL Room Size Warm Time Run Cut W Exit.
pose proof Ord as(BsKey&_).
assert(Min:sourceBase<=w2n bs/\88<=w2n pl).
{ unfold sourceBase;change(w2n YG)with 2701132496 in SP;lia. }
assert(End:w2n cut+176=w2n arr+128)by(apply YiQ6;lia).
pose proof(Yihq cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo D Sys At U Pair Key Entry
ltac:(lia)Floor(proj1 Min)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)BufTx Al Selected Directory ltac:(lia)KeyBo BoArr ArrBuf BsKey Nib SP PL ltac:(lia)ltac:(lia)Room Size Ord ltac:(lia)Warm Time Run Cut)as Done.
split;[exact Done|].
destruct Done as(((X&Ts&_&_&_&_&_& (Low&w&item&W0&Data& (Band&_) &_) &_) &_) &_).
rewrite W in W0;injection W0 as<-.
pose proof(proj1(proj1 Ts))as(h&_&_&_&_&_&_&_&TF&FM&_).
pose proof(YO9 last final ws bs pl cut X item Low Exit Data)as Post.
exists item;refine(Yige final ws bs(n2w 88)cut item buf tx packet ltac:(lia)_).
destruct Post as(Start&Place&Slot&Width&Header&Ready&Loc&_).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QYc.
Module QWz.
Import QBa.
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
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QT QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QJ Qac QGx QAx QYc QHg QaR QN Qaq QG Qaz Qvx Qu4 QsT QwU QfJ QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QY QaQ QaI QU Qae.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Lemma Yihs {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YMQ s dir tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->YlX s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybn s bs _ os YaF Block ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yj s bs 72=Word(Yx q))in Field.
assert(r=q)by(apply(Ya8 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YV;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YV;lia.
Qed.
 
Theorem Yiht input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let cut:=Ydz arr in
let wanted:=YgR pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\Y4i cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ scan u tx wanted/\Ykd scan u tx in
FLOOKUP(globals sys)YbC=Some(ValWord buf) ->forall reserve X,Yr9 reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn scan bs tx buf arr msg owns X ->YhN scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Ydp sources b n) ->
(forall p k,Ydp sources p k ->w2n fence<=w2n p) ->Y4i cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcG bentry bs ->YcG scan bs) ->Yoh bentry bs bo arr tx buf wlo scan ->
(forall a,YB tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->Yak bs tx ->w2n(YE bs)+52<=w2n bo ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yby scan msg ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbJ,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->Inv last/\exists next,Yg9 final ws bs(n2w 88)cut(fun p k=>YV p k packet 96)next.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit.
pose proof(YiPP scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y4x scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yihs scan bs tx msg fence first bo buf dir owns(Ydp sources)Rt Span Before Hi Above)as Peers.
pose proof(YhdB scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Yby scan msg ->YmA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh5s scan msg dir tx Span ltac:(lia)). }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLZ scan scan bs tx eq_refl))(conj Hdr(conj Payload(conj Link(conj Carry Tx))))))))).
- exact(conj(YHf scan scan tx wanted eq_refl)(YUv scan tx)). }
exact(Yihr input ctxt s0 k sys scan last final ws scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
D Sys Path U P Key Initial Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit).
Qed.
End QWz.
Module QQt.
Import Qdo QBa QDd Qxf QY QZ Qaq QMP.
Import HostMemory.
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
Import QaA Qij QcI Qpp Qxf QbT QeE Qar QgV QT Qag QU QbF QsD Qan QIM QgT QfG Qx2 QLZ Qd6 Qa6 QmA Qcz Qai Qaf QJ Qb8 Qac Qqw Qfm QDu Qr4 QzL QGx QuM QzW QAx QWz QBH Qaa QN Qaq Qas QG Qaz Qvx QyD Qu4 QsT QfJ QsS Qck QbN Qae QdX QIk QB8 Qyz QA8 QwU QHg.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Theorem Yihu input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9(YdF(Ydz arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Yba start ws ->Yby b msg ->Yl b=Yl en ->Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q) ->YlM en dir ->YaC en ws item ->Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 en dir tx ->96<=w2n stop-w2n packet ->YqS tailfin en tx packet ->YEr item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(YbB,b)=(None,final) ->let High:=YdF(Ydz arr)item in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm en ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgR pl bo a ->YfA owns lo bs arr buf a) ->exists mid,reached YbB b YbJ mid/\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
Yj mid bs 32=Yj b bs 32/\account_snapshot b mid bs tx/\
Yg9 mid ws bs pl(Ydz arr) (YdF(Ydz arr)item)item/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydn mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,Yo tailfin hp0/\Yia tailfin tx hp0 outer sources/\
YhN tailfin hp0 sources(Ydp sources) /\
(forall w q,YaC en w q ->Yaw(Ydp sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) /\
Ygq tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->Yaw(YGq(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yia mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
exists last rv,evaluate(YbJ,mid)=(Some(panSem.Return rv),last) /\
Yl final=Yl last/\clock final=clock last/\
(YcG b bs ->YcG last bs) /\
Yoh b bs bo arr tx buf lo last/\
(forall a,YB tx 72 a ->memory last a=memory b a) /\
(YqK mid last bs tx sources/\mark_step mid last bs tx) /\
Ykd mid last tx/\
(exists Z,YkB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Ydn last bs tx buf arr msg owns Z/\YhN last hp0 sources Z/\
YlX last bs bo buf(Ydp sources) /\
Y4i(Ydz arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\
exists next,Yg9 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YV p k packet 96)next).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words.
assert(HighSeed:forall p k,High p k ->seed p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeCg b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
exists mid;split;[exact Site|].
destruct(history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
split;[exact Transport|].
split.
{ unfold Yj;apply KeepBlock;right;unfold YB.
rewrite Yq by(pose proof(w2n_lt buf);lia);lia. }
split;[exact StableB|split;[exact MidData|]].
exists X;refine(conj Ext(conj RegX(conj WorkX _))).
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep(conj Directory _))))))))).
destruct Use as(Above&Use);split;[exact Above|].
destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydp sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ypx tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)YbB b _ _(YP _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
destruct(Yiht input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo
D RootSys(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Site))U P Key(YdF(Ydz arr)item)X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Time Eval ltac:(lia)Name Exit)as((((Z&Post&WorkZ&RowsZ&Geo&St&_&PayloadZ&LinkZ&CarryZ&TxZ) &_) &_&Snap) &Data).
exists last,rv;do 8(split;[assumption|]).
split;[exists Z;exact(conj Post(conj WorkZ(conj RowsZ(conj Geo PayloadZ))))|exact Data].
Qed.
End QQt.
Module QXh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qar QbF QsD QiG Qd6 QmA QAM Qbp9 QFP Qac QzL Qca0 QaR Qas QsT QK9 Qae Qc4w QIk.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzW QMP Qr4 QGx Qpf QcI Qaq Qcj.
Lemma Yihv(t en b:S)bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws:YEr item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->YaC en ws item ->Yl9 t en bs pl rows n bo arr tx log buf msg fence first packet stop ->YmP bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->forall p len,seed p len ->88<=w2n p/\24<=len/\(forall hp,Yo b hp ->w2n p+len<=w2n hp) /\
w2n arr+128<=w2n p/\YV p len packet 96/\
(w2n p+len<=w2n tx \/w2n packet+96<=w2n p).
Proof.
intros(h&outer&src&hp&old&fresh&warm&Parts&Ptr&_&Rows&_&_&_&_&Both)Frame Live(_&_&_&_&Keys)Bands Arr Bs Tx Order p len Part.
assert(Top:forall q,Yo b q ->q=h).
{ intros q H;change(Yo(Yl b)q)in H;rewrite Frame in H.
unfold Yo in H,Ptr;rewrite Keys in H by(cbn;tauto);rewrite Ptr in H;now injection H. }
destruct(proj1(Parts p len)Part)as[(Seg&Low)|Source].
- pose proof(YiQ6 arr Arr)as Cut.
destruct Live as(q&H&_&_&_&_&_&_&_&Ready).
pose proof(YIN en q item p len(YaQ en q item Ready)Seg)as(_&Wide&Fit).
assert(E:q=h)by(apply Top;change(Yo(Yl b)q);now rewrite Frame).
pose proof(Bands p len Seg)as Range.
split;[lia|split;[exact Wide|split]].
+intros top At;rewrite(Top top At),<-E;exact Fit.
+unfold YV;lia.
- pose proof(YhVy t h src _ Rows Ptr p len Source)as(Start&Wide&Fit).
destruct Source as(r&I&W&J).
pose proof(YIN t h r p len(proj1(Rows r I W))J).
pose proof(proj1(Both r I W)).
refine(conj Start(conj Wide(conj _ _))).
+intros top At;rewrite(Top top At);exact(Fit h Ptr).
+unfold YV;lia.
Qed.
End QXh.
Module QVU.
Import Qaq Qpr Qvx Qxq.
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
Import QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN Qas Qae QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Yihw(t en b:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)dir seed item ws:YEr item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->YaC en ws item ->YKb en dir ->Yo5 en dir tx ->w2n tx<=w2n packet ->forall hp parts c k,YTz b hp dir 20 24 parts c k ->forall p len,seed p len ->YV c k p len.
Proof.
intros(h&outer&src&top0&old&fresh&warm&Parts&_&_&Rows&_&_&_&_&Both)Frame Live(top&ps&rs&zs&ix&Dir&_&_&Gap)
((bound&other&recs&zones&Catalog&Limit&_) &_)Low hp pieces c k Piece p len InSeed.
pose proof(f_equal(@memory 64 _)Frame:memory b=memory en)as Same.
destruct(proj1(Parts p len)InSeed)as[(Seg&_)|(r&I&W&J)].
- refine(Gap ws item Live c k(or_introl _)p len Seg).
refine(YvX en b top hp dir ps pieces rs zs Dir _ c k(or_introl Piece)).
intros;now rewrite Same.
- assert(Read:Yen en bound dir other recs zones c k).
{ refine(YvX en b bound hp dir other pieces recs zones Catalog _ c k(or_introl Piece)).
intros;now rewrite Same. }
pose proof(Limit c k Read);pose proof(proj1(Both r I W)).
pose proof(YIN t h r p len(proj1(Rows r I W))J).
left;lia.
Qed.
Lemma Yihx(s:S)hp dir registry R X(seed:word 64->N->Prop):Yjp s hp dir registry R X ->
(forall parts c k,YTz s hp dir 20 24 parts c k ->forall p len,seed p len ->YV c k p len) ->Yjp s hp dir registry R(fun p len=>X p len \/seed p len).
Proof.
intros(Name&Low&A)Clear.
destruct(YJ6 _ _ _ _ _ A)as(ks&ns&ord&half&AT).
refine(conj Name(conj Low(Y2G _ _ _ _ _ ks ns ord half _))).
refine(Y9e s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)_(fun _ V=>V)).
apply Y8G;intros p len Own c k Seg.
pose proof(YV5 s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
destruct Own as[Private|[[Old|New]|Member]].
- exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
- exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_introl Old))).
- exact(Clear _ c k Piece p len New).
- exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.
Lemma Yihy(s origin:S)hp registry R packet X seed:Ye7 X origin s hp registry R packet ->YeNF seed hp registry R ->Ye7(fun p len=>X p len \/seed p len)s s hp registry R packet.
Proof.
intros((Group&Old&_) &Regions)New.
refine(conj(conj Group(conj _(fun _ _ _ _ _=>eq_refl)))Regions).
intros p len[O|Nw];[exact(Old p len O)|exact(New p len Nw)].
Qed.
Lemma Yihz(s:S)bs tx buf arr msg owns X(seed:word 64->N->Prop):Ydn s bs tx buf arr msg owns X ->Ydn s bs tx buf arr msg owns(fun p len=>X p len \/seed p len).
Proof.
intros((K&Mark) &B&L&I&Look).
refine(conj(conj(or_introl K)_) (conj(or_introl B)(conj(or_introl L)(conj _ _)))).
- intros h r H R A p len P;left;exact(Mark h r H R A p len P).
- intros h r H R A p len P;left;exact(I h r H R A p len P).
- intros h old fresh warm H Bl Tx Msg G a C.
destruct(Look h old fresh warm H Bl Tx Msg G a C)as(p&len&Part&At).
exists p,len;exact(conj(or_introl Part)At).
Qed.
End QVU.
Module QYm.
Import Qaq Qpr Qvx Qxq.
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
Import QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN Qas Qae QJ Qac QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS QCs Qby QSi QLZ QGx Qxf QWr Qea.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem Yii0(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:YEr item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->YaC en ws item ->Yl9 t en bs pl rows n bo arr tx log buf msg fence first packet stop ->YmP bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YKb en dir ->Yo5 en dir tx ->Yxp b dir buf tx(YdF(Ydz arr)item) ->Ysv b bs ->Yb1 b tx ->named_storage_index_covered b X ->Ydn b bs tx buf arr msg owns X ->YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>
(exists origin registry regions,Ye7 X origin b hp registry regions packet/\Yjp b hp dir registry regions X/\
Yk7 registry regions records zones/\
forall p len,seed p len ->
(forall c k,regions c k ->YV p len c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->YV p len c k) /\YV p len ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) ->exists Y,(forall p k,seed p k ->Y p k) /\
Yr9(YdF(Ydz arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydn b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&
(Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhX4 b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/seed p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(Yihz b bs tx buf arr msg owns X seed Work))).
refine(conj _(conj Span(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(Yihy b origin hp registry regions packet X seed Group _) (conj _ Private)).
- intros p len Part.
destruct(Yihv t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)(Away p len Part)))).
- exact(Yihx b hp dir registry regions X seed Accounts(Yihw t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp)).
Qed.
End QYm.
Module QYn.
Import Base.
Import words.
Import panSem.
Import QNc Qb7l Qby QaR QY Qas Qbq Qb9 Qcj Qbs QaQ QaW Qaz Qa9 Qaq Qae QaH Qbd Qea QCs QBn Qb7d Q8G QEI QjH.
Open Scope N_scope.
Import finite_map.
Import QaI QSi QyD QOS QbP QzK Qa3 QNT Qb7k.
 
Lemma Yii1 {F}(s:state 64 F)bs tx msg fence first owns buf arr:Y7 s bs tx msg fence first owns ->Yj2 s bs tx buf arr ->YBo s ->Ysv s bs/\
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->YV b len buf 64.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_)Prot Pair.
assert(R:forall r,List.In r(old++fresh) ->Ybd s top r).
{ intros r J;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl J)))). }
split.
- split;[exact Pair|].
intros hp ix row P Name Si Ready Eq.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
destruct(Ybn s bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&ListEq& (_&Field) &_).
change(Yj s bs 72=Word(Yx q))in Field.
change(Yx row=theWord(Yj s bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(Member:List.In q(old++fresh))by(apply in_or_app;left;rewrite ListEq;apply in_elt).
assert(row=q)by(exact(Ya8 s top top row q(YaQ s top row Ready)(R q Member)Eq)).
subst row;intros b len c k B C.
exact(proj1(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))b len c k(or_intror(or_intror(ex_intro _ q(conj Member B))))C).
- intros hp ix P Name Si b len Seg.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
destruct(proj2(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))buf 64 b len(conj eq_refl eq_refl)Seg);[now right|now left].
Qed.
 
Theorem Yii2 {F}(prior s:state 64 F)bs tx msg fence first owns buf arr dir(keep:word 64->N->Prop):Y7 s bs tx msg fence first owns ->Yj2 s bs tx buf arr ->YBo s ->YrA prior s ->
(forall h,Yo prior h ->w2n h<=w2n tx) ->
(forall h ix,Yo prior h ->FLOOKUP(globals prior)(Yag true)=Some(ValWord(Yx ix)) ->YaB prior h ix ->w2n dir<=w2n(Yx ix) /\
Yaw(fun p k=>keep p k/\w2n p<w2n h)ix) ->Yxp s dir buf tx keep/\Ysv s bs.
Proof.
intros Rt Prot Pair Origin Limit Old.
destruct(Yii1 s bs tx msg fence first owns buf arr Rt Prot Pair)as(Sep&Buf).
split;[|exact Sep].
intros hp ix H N I b len Seg.
destruct(Origin hp ix H N I)as(h&P&G&R).
destruct(Old h ix P G R)as(Low&Away).
pose proof(Yt4 prior h ix b len(YaQ prior h ix R)Seg).
destruct R as(Base&Width&Wide&Live).
pose proof(Yhi _ _ _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Limit h P).
unfold YiPN;split;[lia|split;[lia|split;[exact(Buf hp ix H N I b len Seg)|]]].
intros p k K;destruct(N.lt_ge_cases(w2n p)(w2n h))as[Earlier|Later];[|left;lia].
destruct(Away p k b len(conj K Earlier)Seg);[now right|now left].
Qed.
End QYn.
Module QPo.
Import Qaq Qpr Qvx Qxq.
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
Import QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN Qas Qae QJ Qac QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS QCs Qby QSi QLZ QGx Qxf QWr Qea.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYm QYn QyD QzK Qa3 QEI QsT Qcj.
 
Definition YmD(tx:word 64)prev(p:word 64)len:=88<=w2n p/\16<=len/\w2n p+len<=w2n tx/\
forall c k,YZ prev c k ->YV p len c k.
Lemma Yii3(t en:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)seed item prev:YEr item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->YpP tx prev item ->forall p len,seed p len ->forall c k,YmD tx prev c k ->YV p len c k.
Proof.
intros(h&outer&src&hp&old&fresh&warm&Parts&Ptr&_&Rows&_&Floor&_)Step p len Part c k(L&W&End&Clear).
destruct(proj1(Parts p len)Part)as[(Seg&_)|(r&I&Width&Seg)].
- destruct(Step c k L W End Clear p len Seg);[now right|now left].
- pose proof(YIN t h r p len(proj1(Rows r I Width))Seg).
specialize(Floor r I);right;lia.
Qed.
Theorem Yii4(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:YEr item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->YaC en ws item ->Yl9 t en bs pl rows n bo arr tx log buf msg fence first packet stop ->YmP bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YKb en dir ->Yo5 en dir tx ->YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpP tx i q) ->Yj2 b bs tx buf arr ->YBo b ->YrA sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev) ->Yb1 b tx ->named_storage_index_covered b X ->Ydn b bs tx buf arr msg owns X ->YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>
(exists origin registry regions,Ye7 X origin b hp registry regions packet/\Yjp b hp dir registry regions X/\
Yk7 registry regions records zones/\
(forall c k,regions c k ->(c=packet/\ k=96) \/YmD tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->YmD tx prev c k) /\YmD tx prev ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) ->exists Y,(forall p k,seed p k ->Y p k) /\
Yr9(YdF(Ydz arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydn b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(Yii2 sys b bs tx msg fence first owns buf arr dir(YdF(Ydz arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window&Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir&Away).
split;[exact Dir|].
intros p k c len((Seg&_) &_)Part.
destruct R as(Base&W&Wide&Content).
destruct(Yhi _ _ _ _ _ _ Content Base Wide c len Part)as(L&Size&End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
refine(Yii0 t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&
(Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
pose proof(Yii3 t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part)as Clear.
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|Pre];[|exact(Clear c k Pre)].
destruct(Yihv t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange).
split;[intros c k Z;exact(Clear c k(Segs c k Z))|exact(Clear ad 24 RecordRange)].
Qed.
End QPo.
Module QQl.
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
Import Qpp Qpr QPo Qpf Qaq Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
 
Theorem Yii5(s origin:S)hp registry regions out X ws bs pl msg prev(tx arr:word 64):Ye7 X origin s hp registry regions out ->Yg9 s ws bs pl msg X prev ->X(n2w 88)(w2n arr+128-88) ->w2n bs<=w2n arr ->w2n hp<=w2n tx ->
(forall c k,regions c k ->YmD tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->YmD tx prev c k) /\YmD tx prev ad 24.
Proof.
intros(((Group&_) &Sep&_) &Bound&_) (_&_&_&_&_&_&Loc&High)Front Ord Hp.
assert(Clear:forall c k,88<=w2n c ->24<=k ->w2n c+k<=w2n hp ->
(forall p len,X p len ->YV p len c k) ->YmD tx prev c k).
{ intros c k L Wide End Apart.
unfold YmD;split;[exact L|split;[lia|split;[lia|]]].
intros p len Part;destruct(Loc p len Part)as[(_&E)|After].
- specialize(Apart _ _ Front);unfold YV in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart;right;lia.
- destruct(Apart p len(High p len(conj Part After)));[now right|now left]. }
split.
- intros c k Z;destruct(Bound c k Z)as(L&W&End).
refine(Clear c k L W End _);intros p len Part.
destruct(Sep p len Part)as(_&_&_&A&_);exact(A c k Z).
- intros ad r Member.
destruct(Group ad r Member)as(_&_& (_& (Live&_) &_) &_&Low&Limit).
split.
+intros c k Seg.
destruct(YIN s hp r c k Live Seg)as(Start&Width&End).
pose proof(proj1 Live)as Base.
refine(Clear c k ltac:(unfold sourceBase in Base;lia)Width End _).
intros p len Part;destruct(Sep p len Part)as(_&_&_&_&Rows).
exact(proj1(Rows ad r Member)c k Seg).
+refine(Clear ad 24 Low(N.le_refl _)Limit _).
intros p len Part;destruct(Sep p len Part)as(_&_&_&_&Rows).
exact(proj2(Rows ad r Member)).
Qed.
End QQl.
Module Q9z.
Import QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4.
Open Scope N_scope.
 
Local Opaque Yh guestAst evaluate.
Theorem Yii6 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9(YdF(Ydz arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Yba start ws ->Yby b msg ->Yl b=Yl en ->Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q) ->YlM en dir ->YaC en ws item ->Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 en dir tx ->96<=w2n stop-w2n packet ->YqS tailfin en tx packet ->Ys9(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpP tx i q) ->YBo b ->YrA sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev) ->Yb1 b tx ->named_storage_index_covered b initialX ->Ydn b bs tx buf arr msg owns initialX ->YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>
(exists origin registry regions,Ye7 initialX origin b hp registry regions packet/\Yjp b hp dir registry regions initialX/\
Yk7 registry regions records zones/\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,Ye7 oldX prior last hp0 registry oldRegions oldPacket/\
Yg9 last oldWS bs oldPl oldMsg oldX prev/\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx/\
forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(YbB,b)=(None,final) ->let High:=YdF(Ydz arr)item in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm en ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgR pl bo a ->YfA owns lo bs arr buf a) ->exists seed,YEr item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\
exists mid,reached YbB b YbJ mid/\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
Yj mid bs 32=Yj b bs 32/\account_snapshot b mid bs tx/\
Yg9 mid ws bs pl(Ydz arr) (YdF(Ydz arr)item)item/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydn mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,Yo tailfin hp0/\Yia tailfin tx hp0 outer sources/\
YhN tailfin hp0 sources(Ydp sources) /\
(forall w q,YaC en w q ->Yaw(Ydp sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) /\
Ygq tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->Yaw(YGq(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yia mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
exists last rv,evaluate(YbJ,mid)=(Some(panSem.Return rv),last) /\
Yl final=Yl last/\clock final=clock last/\
(YcG b bs ->YcG last bs) /\
Yoh b bs bo arr tx buf lo last/\
(forall a,YB tx 72 a ->memory last a=memory b a) /\
(YqK mid last bs tx sources/\mark_step mid last bs tx) /\
Ykd mid last tx/\
(exists Z,YkB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Ydn last bs tx buf arr msg owns Z/\YhN last hp0 sources Z/\
YlX last bs bo buf(Ydp sources) /\
Y4i(Ydz arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\
exists next,Yg9 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YV p k packet 96)next).
Proof.
intros owns Reg D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(Y7C item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
exists seed;split;[exact Seed|].
refine(Yihu input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(Yii4 sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&E&F1&G&H&J&K&M&N1&O&Q&R&T&V&W&
(Heat& (origin&registry&regions&Group&Accounts&Private&last&prior&hp0&oldRegions&oldPacket&oldX&oldWS&oldMsg&oldPl&PrevGroup&Data&Front&Hp&Sub) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
destruct(Yii5 last prior hp0 registry oldRegions oldPacket oldX oldWS bs oldPl oldMsg prev tx arr PrevGroup Data Front Order Hp)as(Earlier&Slots).
split;[|exact Slots].
intros c k Z;destruct(Sub c k Z)as[Packet|OldRegion];[now left|right;exact(Earlier c k OldRegion)].
Qed.
End Q9z.
Module Q5l.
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
Import asm.
Import Parameters.
Import QaA Qfo Qbd Qar QA8 QY QT QNT QbF QGl Qt6 QboE Qc8i QMV Qvv Qa9 Qb9 QAx QBn QeJ QjH QaI QaR QN QSh Qas Qaz Qvx QyD QsT Qb8w QsS Qae Qea Qcj.
Open Scope N_scope.
Import QUt QcTq QcTs QU8 QMV QaQ Qaq QY Qas Qb8w Qvv QaI QsT Qc52 Qt6 Qcj Qb9 Qkm QGx Qxf Qc8i QQ QG QJ Qu4 Qea Qac Qa3 QN QT QcTt Qb8E.
Import HostMemory.
Import Q3E Qyz QwU Qc3w QK9 QZ QHg Qcao Qpp QIM Qcan.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem Yii7(initial b mid last final:S)ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X lo:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->Yb1 b tx ->FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->Yoh b bs bo arr tx buf lo last ->
(forall a,YB tx 72 a ->memory last a=memory b a) ->Yia mid tx hp0 outer sources ->Ykd mid last tx ->YqK mid last bs tx sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->YkB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn last bs tx buf arr msg owns X ->YhN last hp0 sources X ->YlX last bs bo buf(Ydp sources) ->Y4i(Ydz arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->exists next,Yg9 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YV p k packet 96)next/\
Yigf mid ws bs pl(Ydz arr)tx next/\
forall(s z prev:S)ret h0 previous prior oldTx oldOwn,Yl s=Yl final ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtO prev h0 bs tx previous prior ->Yj s bs 32=Yj prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yx br) ->Yb9(YZ br)prev s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB prev h0 q ->Yzz prev bs(Yx q) ->Yb9(YZ q)prev s) ->
(forall q,List.In q prior ->YaB prev h0 q ->Yaw(YdF(Ydz arr)next)q) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->forall b k,YZ r b k ->YiQG h0 previous oldOwn b k) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->R c k) /\
Yb9 R s z/\Yl w=Yl z/\YhE w h R bs tx arr finalRows peers.
Proof.
intros owns M Order Front Small Before Fit K L T Packet Fields Name Exit(_&Rows&_)Tx Directory Snap St Floor Pair Loop Work R Peers(Min&w&item&W&Data& (Band&FromMid) &High).
rewrite Name in W;injection W as<-.
exists item;split.
- pose proof(YO9 last final ws bs pl(Ydz arr)X item Min Exit Data)as Post.
refine(Yige final ws bs(n2w 88) (Ydz arr)item buf tx packet Packet _).
destruct Post as(Start&Place&Slot&Width&Header&Ready&Loc&_).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact FromMid|].
intros s z prev ret h0 previous prior oldTx oldOwn En At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks Run.
pose proof(eq_trans En Exit)as E.
pose proof(Y3m last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as Post.
pose proof(proj1(proj1 Post))as(hp&os&fs&warm&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb1 s tx).
{ apply(YhK b s tx Fields).
intros spec I;pose proof(YCz spec I).
transitivity(Yj last tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
destruct High as(Apart&Runtime&_).
refine(YiQI initial mid s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X item prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks(YMf mid s tx hp0 outer sources Directory(YDG mid last s tx E Snap)Ts)
(proj1 Post)(Yzv last s bs tx buf arr msg owns X E Work)
(YhdA mid last s bs tx sources E St)(YWd last s bs bo buf _ E Peers)Order Front Small Before Fit OB OT K L T(YpT last s bs _ E Rows)FieldsE(YS3 last s hp0 sources X E R)Floor Pair(YuU last s bs tx msg fence first _ E Runtime)_ Run).
intros r I Width p k c len Hi Seg.
destruct(proj1(Apart p k Hi)c len(or_introl(ex_intro _ r(conj I(conj Width Seg)))))as[A|B];[now right|now left].
Qed.
End Q5l.
Module Q9G.
Import QDu QBa QDd QAx QgV.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Theorem Yii8 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock final ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Yba start ws ->Yby b msg ->Yl b=Yl en ->Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q) ->YlM en dir ->YaC en ws item ->Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 en dir tx ->96<=w2n stop-w2n packet ->YqS tailfin en tx packet ->Ys9(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->YaC sys v prev ->
(forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpP tx i q) ->YBo b ->YrA sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev) ->Yb1 b tx ->named_storage_index_covered b initialX ->Ydn b bs tx buf arr msg owns initialX ->YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>
(exists origin registry regions,Ye7 initialX origin b hp registry regions packet/\Yjp b hp dir registry regions initialX/\
Yk7 registry regions records zones/\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,Ye7 oldX prior last hp0 registry oldRegions oldPacket/\
Yg9 last oldWS bs oldPl oldMsg oldX prev/\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx/\
forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(YbB,b)=(None,final) ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm en ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgR pl bo a ->YfA owns lo bs arr buf a) ->exists next,Yg9 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YV p k packet 96)next/\
(forall p k,YdF(Ydz arr)next p k ->w2n p<w2n tx ->YZ item p k) /\
(exists mid sources,reached YbB b YbJ mid/\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
Yj mid bs 32=Yj b bs 32/\YiPG b mid bs/\
YqK mid final bs tx sources/\mark_step b final bs tx) /\
forall(s z priorState:state 64 HostMemory.HostMemory)ret h0 previous prior oldTx oldOwn,Yl s=Yl final ->reached Ybm en(Yi guestFn_merge_tx_into_block)s ->YhE priorState h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtO priorState h0 bs tx previous prior ->Yj s bs 32=Yj priorState bs 32 ->memaddrs s=memaddrs priorState ->be s=be priorState ->
(forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yx br) ->Yb9(YZ br)priorState s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB priorState h0 q ->Yzz priorState bs(Yx q) ->Yb9(YZ q)priorState s) ->
(forall q,List.In q prior ->YaB priorState h0 q ->Yaw(YdF(Ydz arr)next)q) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->forall b k,YZ r b k ->YiQG h0 previous oldOwn b k) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->R c k) /\
Yb9 R s z/\Yl w=Yl z/\YhE w h R bs tx arr finalRows peers.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(Yii6 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
RootSys ToEn Key Time InputOrder Sponge DirFloor Words)as(seed&_&mid&Site&Transport&SlotMid&StableB&MidData&X&_&_&_&hp0&outer&sources&hp&old&fresh&warm&_&_&_&_&Floor&Apart&_&_&Directory&_&last&rv&_&Exit&_&_&Carry&Tx& (St&MarkStep) &Snap& (Z&Loop&WorkZ&RowZ&Peers&Payload) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ RootSys ToEn)as At.
assert(W:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)YbB b _ _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Build))eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_).
pose proof(proj1 Ord)as BsKey.
change(w2n YG)with 2701132496 in Sponge.
destruct(Yii7 start b mid last final ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources Z lo
M ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Name W Exit Carry Tx Directory Snap St Floor Apart Loop WorkZ RowZ Peers Payload)as(next&Data&FromMid&Finish).
exists next;split;[exact Data|split].
{ intros p k High Early;exact(proj1(FromMid item MidData p k High Early)). }
split.
{ exists mid,sources;split;[exact Site|split;[exact Transport|split;[exact SlotMid|split;[exact(proj1 StableB)|]]]];split.
- exact(YhdA mid last final bs tx sources Exit St).
- exact(YE5 b mid final bs tx(proj2 StableB)(YE5 mid last final bs tx MarkStep(YLZ last final bs tx Exit))). }
intros s z priorState ret h0 previous prior oldTx oldOwn E Path.
exact(Finish s z priorState ret h0 previous prior oldTx oldOwn E(Yn _ _ _ _ _ _ At Path)).
Qed.
End Q9G.
Module QMH.
Import QfO QAM QDu Q8p Qsj QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition history_cache_origin(sys:S) (tx arr:word 64)next:=forall w prev,YaC sys w prev ->exists item,YpP tx prev item/\
forall b k,YdF(Ydz arr)next b k ->w2n b<w2n tx ->YZ item b k.
Definition Yii9(s:S)bs tx arr next:=exists(priorState:S)h0 previous prior oldTx oldOwn,YhE priorState h0 oldOwn bs oldTx arr previous prior/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\w2n h0<=w2n tx/\
YtO priorState h0 bs tx previous prior/\
Yj s bs 32=Yj priorState bs 32/\
memaddrs s=memaddrs priorState/\be s=be priorState/\
(forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yx br) ->Yb9(YZ br)priorState s) /\
(forall q,List.In q prior ->Yau q=32 ->YaB priorState h0 q ->Yzz priorState bs(Yx q) ->Yb9(YZ q)priorState s) /\
(forall q,List.In q prior ->YaB priorState h0 q ->Yaw(YdF(Ydz arr)next)q) /\
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->forall b k,YZ r b k ->YiQG h0 previous oldOwn b k).
Definition YiiA(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev(ceiling:word 64):=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists initialX,Yj2 b bs tx buf arr/\
Yby b msg/\YBo b/\
YrA sys b/\
named_storage_index_covered b initialX/\
Ydn b bs tx buf arr msg owns initialX/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>
(exists origin registry regions,Ye7 initialX origin b hp registry regions packet/\Yjp b hp dir registry regions initialX/\
Yk7 registry regions records zones/\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,Ye7 oldX prior last hp0 registry oldRegions oldPacket/\
Yg9 last oldWS bs oldPl oldMsg oldX prev/\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n ceiling/\
forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix).
Definition YiiB(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev:=YiiA sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev tx.
Import Qvm Qc8k QfM Qbf QQw.
 
Definition YiiC(sys:S)bs(tx arr:word 64) (Post:table_instance ->Prop) :=forall z h0 previous prior oldTx oldOwn,YhE z h0 oldOwn bs oldTx arr previous prior ->w2n h0<=w2n tx ->(Yhbo z bs arr/\Yih7 z sys bs h0/\YtO z h0 bs tx previous prior) ->Yj sys bs 32=Yj z bs 32 ->memaddrs sys=memaddrs z ->be sys=be z ->
(forall q,List.In q(previous++prior) ->YaB z h0 q ->Yb9(YZ q)z sys) ->
(forall q,List.In q prior ->Yau q=32 ->YaB z h0 q ->Yzz z bs(Yx q) ->target_clear sys bs tx arr q ->Post q).
End QMH.
Module Qxr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QKv QkL QiM QfL Qdb Qte QuH Qj2 QaJ QcW FrameIterationWork Qba QbZ Qak QjB Qbx Qa1 QaK Qje QaE Qcr QzT QJ Qkq QON QN QAa Qat Qqu Qt3 Qh9 Qi4.
Import Qre.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import Qaa QeX Qiu Qb0 Qap QG.
Definition YwX {F}(Live:state 64 F->Prop)(s a b:state 64 F)lower:=exists pre pc,let y:=YjN(dec_clock pre)b pc in
Qbx.driver_prefix s pre/\live_history Live s pre/\
Yam Yap pre=true/\evaluate(YU,dec_clock pre)=(None,y) /\
Yam Yap y=true/\lower<clock y/\
a=Ybk(Ya0(dec_clock pre))pc/\
eval(dec_clock pre)(Ya9(strlit "ev")0)=Some pc/\
forall j,~YbP(dec_clock pre)y j.
Lemma YiiD(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8)byte precondition:reached QG.entry_call start driver head ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->YbS start x) ->dispatch_ready byte precondition start(lower+1) ->YwX Live head a b lower ->reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->List.In(w2n op)Yfr ->evaluate(YA,a)=(None,b) ->w2n op=byte ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec.
Proof.
intros Root Heads Ready(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Writer Body Byte ev rec Ex Fr Gap.
set(y:=YjN(dec_clock x)b pc)in*.
destruct(YaL YI YU(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YBr(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
refine(Ready head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)N1 N2 _ NK Pc(Yn _ _ _ _ _ _ Root Site)Body eq_refl Fetch Byte ev rec Ex Fr Gap).
intros[I _];contradiction.
Qed.
End Qxr.
Module QcbJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qba Qbx Qa1 QaK Qcg QaE QJ Qac QN Qat QiT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import Qiu Qdo.
 
Definition YiiE {F}(Live:state 64 F->Prop)head bs tx lower:=forall x y,live_history Live head x ->Qbx.driver_prefix head x ->Yam Yap x=true ->Live x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Live y ->account_snapshot x y bs tx.
Lemma YenA {F}(Live:state 64 F->Prop)head bs tx lower:YiiE Live head bs tx lower ->forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->account_snapshot head x bs tx.
Proof.
intros Step x Hist;induction Hist as[|a b P IH Past On Run A B];intros Next Cut.
- exact(YdX head head(Yc0 head)bs tx eq_refl(Yjd head bs tx)).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
exact(Ych head a b bs tx(IH On ltac:(lia))
(Step a b P Past On A Run Next Cut(B Next))).
Qed.
End QcbJ.
Module QcbK.
Import Qxr QcUz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qms QcbJ Qdo QcTk QcM Qas QaI Qbh QZ Qaq QY.
Import QcW.
Definition YiiF {F}(Live:state 64 F->Prop)head bs tx lower:=forall x y,live_history Live head x ->Qbx.driver_prefix head x ->Yam Yap x=true ->Live x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Live y ->forall cost,YbP(dec_clock x)y cost ->account_snapshot x y bs tx.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiiG(s:state 64 F)lower:=
(YiiF L s bs tx lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->YwX L s a b(lower-1) ->YdE L s a lower ->L a ->L b ->account_snapshot a b bs tx).
Lemma YiiH(s:state 64 F)lower:mapped s ->YiiG s lower ->YiiE L s bs tx lower.
Proof.
intros M(Finish&Other).
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y)ev rec);now rewrite E]]]]. }
intros pre y History Prefix On0 Before Iter Enabled Cut After.
destruct(YeL pre On0)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)
(while_body_run _ _ _ w Guard NZ Cl))as At.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(YiTY driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- destruct(YaL YI Ybu mid)as(j&Cost).
refine(Finish pre(YcQ(dec_clock pre)fin(strlit "done"))History Prefix On0 Before Iter Enabled Cut After(12+j)_).
exists mid,fin,j;exact(conj Select(conj Done(conj Frame(conj End(conj Cost(conj eq_refl(or_introl eq_refl))))))).
- set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf pre a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(YdX pre out(YjN(dec_clock pre)out pc)bs tx eq_refl(Ych pre a out bs tx(YdX pre pre a bs tx eq_refl(Yjd pre bs tx))_)).
destruct(classic(YeK a op))as[Test|No].
2:{ assert(Edge:YwX L s a out(lower-1)).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj Enabled(conj(N.le_lt_trans _ _ _(N.le_sub_l lower 1)Cut)(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Site Fetch No Body Cut Edge Origin La(Lf(YjN(dec_clock pre)out pc)out eq_refl After)). }
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&Limit&_&_&Bl&_&_&Gr&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Y3s a out bs tx hp os Dom Byte Bl _ _).
+intros i Bound;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros q I.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as Q.
split;[exact Q|];intros b k addr Seg Cell;apply W.
destruct Q as(Lo&_&Wide&Live).
pose proof(Ycw a hp _ _ _ _ Live Lo Wide b k Seg).
unfold YB in Cell;lia.
Qed.
End Driver.
End QcbK.
Module QcbL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qb6 Qar Qko Qav Qes QaJ FrameIterationWork Qba QbZ QbV QbK Qaj QcM Qbx QQ QaK QbO QjN Qai Qcw QJ Qfm Qjk Q0Y QlX Qla QcXg Qie Qid QyH QhD Qdo QeN Qaa QaR QN QG Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiiI input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybk(Ya0(dec_clock x))pc in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->reached QG.entry_call start YA a ->lower<=clock x ->Live x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->exists ev rec root stack tail l ws kb X stamp,YaM x ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
xinv ev rec tail l a/\Yad x ev/\Y8 a/\
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) /\
Ydu stamp a bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start a U P At Past Site Time Lx Head Store.
pose proof(proj1(proj1 Head))as Bank.
destruct(proj1(proj2 Head))as(Full&Floor&Own&Order).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1(Yil start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(Yhq x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaM a ev rec tail)by exact(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill))).
assert(Chain:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya4 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct(Yjv input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(Ymz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)as(_&ws&old&_&_&_&_&_&Cache&_).
assert(Init:Yjc a bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 a((ev,rec)::tail))).
{ refine(YJa a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain ltac:(lia)Cache).
destruct(YA0 x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(Yyt x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
}
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb _ a Init)as(stamp&Pin).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit Time)as Arena.
exists ev,rec,root,stack,tail,l,ws,kb,(Yn0 a((ev,rec)::tail)),stamp.
exact(conj C(conj Nest(conj Xa(conj Buf(conj Arena(conj Key Pin)))))).
Qed.
Lemma YiiJ input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u op owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybk(Ya0(dec_clock x))pc in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->reached QG.entry_call start YA a ->lower<=clock x ->Live x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Y7 u bs tx msg fence first owns ->Qdo.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Kind Rt.
destruct(YiiI input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev&rec&root&stack&tail&l&ws&kb&X&stamp&C&N&Inv&Buf&Arena&Key&Pin).
exact(proj2(YiZE stamp input ctxt s0 k lower x u u pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns
D U P Site Fetch Call Low Kind eq_refl Rt(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)Store C N Inv Buf Arena Key Pin)).
Qed.
End QcbL.
Module QcbM.
Import Qaa QcXs Qi8 QcOV QlX QkQ Qb6 Q0Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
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
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QfL Qee QaJ QcW FrameIterationWork Qba QbZ Qak Qbx Qa1 QaK QbO Qje Qai QaE Qcr QJ QcbL Qjk QeX QcY0 Qmq Qie Qj3 QkG Qdo QaR QN QjE QG Qat Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiiK input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u(op:word 8)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybk(Ya0(dec_clock x))pc in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->reached QG.entry_call start YA a ->lower<=clock x ->Live x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YA4 start lower ->YzY start lower ->Ymg start lower ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->
~YeK a op ->List.In(w2n op)Yfr ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->let y:=YjN(dec_clock x)u pc in
Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->(forall j,~YbP(dec_clock x)y j) ->
((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245)) ->Y7 u bs tx msg fence first owns ->Qdo.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Selected Cr WarmHead Query Tx No Writer Pc y On Run Next Cut NC Kind Rt.
destruct(YiiI input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev&rec&root&stack&tail&l&ws&kb&X&stamp&C&N&Inv&Buf&Arena&Key&Pin).
destruct(YaL YI YU(dec_clock x))as(j&W).
pose proof(YBr(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Tx(Yuk head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
destruct Kind as[IsPaid|CreateByte].
2:{ pose proof(YiDR input ctxt s0 k lower D U P WarmHead Cr head x y j At Past On Run Next Cut(proj1(proj1 Head))W pc u op AS(NC j)N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch CreateByte Arena ev rec(proj1 Inv)Fr Gap(Yem x a ev eq_refl Buf))as Ready.
destruct(proj1(proj2 Head))as(Full&Floor&Own&Order).
pose proof(proj1(Yil start x bs tx msg fence first Full Floor Own))as Res.
destruct(proj2 Res ev rec tail C)as(extra&Rextra&Ch).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YiZh stamp input ctxt s0 k lower x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call Low CreateByte Tx(proj2(proj2(proj2 Head))Past Lx a eq_refl)Store C N Inv Buf Arena Key(YfP bs tx msg fence first x a ev eq_refl Target)
(ex_intro _ extra(conj(Ya4 x a bs tx msg fence first eq_refl extra Rextra)Ch))_ Pin)).
intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(Yn _ _ _ _ _ _ Site Hit)Eq))). }
destruct(Selected head x y j At Past On Run Next Cut(proj1(proj1 Head))W pc u op AS(NC j)N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch IsPaid ev rec(proj1 Inv)Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YiZu stamp input ctxt s0 k lower x u u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsPaid eq_refl Rt(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)Store C N Inv Buf Arena Key(YfP bs tx msg fence first x a ev eq_refl Target)_ Pin)).
intros h AtH En pre Prefix Tpre.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yem x a ev eq_refl Buf)Arena h pre AtH En Prefix Tpre))).
Qed.
End QcbM.
Module Qwg.
Import QcW QaE Qat.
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
Import QTY QbUw QbUx QbV1 Qb4M QbUv Qp6 QiE Qar Qhr QdY Qag QU Qsq QaJ FrameIterationWork Qba QbZ QayX Qwo QCC QaD Qbx Qd6 Qa1 QQ QaK Qab Qcr QJ Qac QcV0 Qiu Qx1 Qb5K Qaa QN QhQ QG Qaz Qbv Qfj Qae QbDb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma YiiL(start s t:S):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 64)) ->evaluate(YA,s)=(None,t) ->Ycl s ->P s ->P t.
Proof.
intros Before After M0 Site Fetch Call(ev&rec&Fr&Lo&Gap&Stack)LiveS.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(Ygq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLV start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YR9 s t _ M Fetch YgLX Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YOY bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
pose proof(YgLW s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
destruct(YgLZ s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm
Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
Lemma YiiM input ctxt s0 k(s t:S) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached QG.entry_call start YA s ->Ykn op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->YhA start pl ->Ycl s ->P s ->P t.
Proof.
intros D start PL Before After M Site Test Fetch Run Digit Stack(prior& (rn&L&Facts) &Bound).
destruct(YgLf input ctxt s0 k s t op pl D M Site Test Fetch Run Digit Stack)as(_&G&_&J&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Facts as(_&_&_&_& (hp&_&_&_&H&_&Max&_) &_).
change(w2n hp<=scratchStart)in Max.
assert(Keep:forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros h a Ptr Low High;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;apply W;lia. }
destruct(YgLU s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte(fun h a Ptr Low High _=>Keep h a Ptr Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
Lemma YiiN input ctxt s0 k(s t:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->Ycl s ->evaluate(YA,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->P s ->P t.
Proof.
intros D start M0 Site Fetch(ev&rec&Fr&Lo&Gap&Stack)Call Before After(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
pose proof Facts as(_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YKh input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)YA s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YR9 s t _ M Fetch ltac:(vm_compute;reflexivity)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgLT bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YS5;lia|lia]. }
destruct(YgLU s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x Ptr;pose proof(Yc3 s hp top H Ptr)as Eq;subst top;exact(W x))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
Definition YiiO(op:word 8):Prop:=YHL(w2n op).
 
Context(head:S)(lower:N)(Live:S->Prop).
Definition YiiP(pending:word 8->Prop) :=forall x y,live_history Live head x ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbP(dec_clock x)y j ->P y) /\
(forall pc u,let a:=Ybk(Ya0(dec_clock x))pc in
reached driver head YA a ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->lower<clock u ->YiTa x y u pc ->P a -> ~Yevq a ->forall op:word 8,eval a Yaq=Some(ValWord(w2w op)) ->Ycl a -> ~YeK a op ->pending op ->P u).
Theorem YiiQ input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->YhA start pl ->w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YiiP YiiO ->YiTb head lower bs pl rows n bo arr tx log buf address msg fence first lo Live.
Proof.
intros D start M Visit Digit PL Before After Steps x y Past Site On Run Enabled Time Lx Ly Px.
destruct(Steps x y Past Site On Run Enabled Time Lx Ly Px)as(Child&Dispatch).
split;[exact Child|].
intros pc u a At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest.
pose proof(Yn _ _ _ _ _ _ Visit At)as Path.
destruct(classic(Ykn op))as[Test|Other].
- exact(YiiM input ctxt s0 k a u op D PL Before After M Path Test Fetch Call Digit Stack Pa).
- destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiiL start a u Before After M Path Fetch Call Stack Pa).
+destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
*unfold w2w in Fetch;rewrite Load92 in Fetch.
exact(YiiN input ctxt s0 k a u D M Path Fetch Stack Call Before After Pa).
*exact(Dispatch pc u At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest(YgD1 a op Other NotHash Not92 Rest)).
Qed.
End Simple.
End Qwg.
Module Qwv.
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
Import Qb4M QbV3 QbUv Qp6 QiM QfL Qar Qan Qba QaD Qa1 QQ QaK Qab Qai QJ Qac Qwg Qov Qjk Qiu QcVn Qaa QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition YiiR(op:word 8):Prop:=List.In(w2n op)Yfr.
 
Theorem YiiS input ctxt s0 k head lower(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj5 head lower Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiR ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiO.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(YiiR op))as[Writer|Reader].
{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest Writer). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YGv start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
destruct Pa as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&_&_&_&Ptr&_&Max&_) &_).
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&G&W).
pose proof(YR9 a b(n2w(w2n op)) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))Fetch(YgLi a _ Kind)E)as J.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YgLU a b bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x H Low High _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply W;lia)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
End Simple.
End Qwv.
Module QcbN.
Import QcTk Qdo QZ QY Qaq Qkm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ BBCopy Qb4M Qp6 QbSB Qtv QbSA QbSD Qb6 Qdb Qar Qav Qes Qan Qn9 Qcx QaJ Qba QbV QbK QcM QaD Qa1 QQ QaK Qab QjN Qai Qcw QJ Qac Qah Qca1 Qwv Qwg Qov Qjk Qiu QrY QlX QZe Qie Qid QeN Qkk Qaa QN Qas QG Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition YiiT(op:word 8):Prop:=YiiR op/\ ~List.In(w2n op)Ym5.
 
Lemma YiiU(start x a u:S)(op:word 8):mapped start ->reached QG.entry_call start YA a ->List.In(w2n op)Ym5 ->eval a Yaq=Some(ValWord(w2w op)) ->Yl a=Yl x ->YbS start x ->payment_packet start bs tx msg fence first x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->Y8 x ->Yd9 a ->w2n log+YJ<=w2n tx ->evaluate(YA,a)=(None,u) ->P a ->P u/\Qdo.account_snapshot a u bs tx.
Proof.
intros M Site Hit Fetch Begin(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_)
(Full&Floor&Own&Order)Store Arena Ready After Call Pa.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Yhq x a root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaM a ev rec tail).
{ destruct Chain as(E1&R1&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(Yie x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yil start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya4 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y8 a)by(change(Y8(Yl a));rewrite Begin;exact Arena).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.
destruct(Yiew a bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))as(addr&high&prior&Low&High&Second&Bound&Gap).
destruct Pa as(other&Live&_).
assert(addr=address).
{ pose proof Live as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Y91 a bs pl rows n bo arr tx log buf address msg fence first lo prior Second(fun p J=>N.le_trans _ _ _ High(Bound p J)))as(items&Rows&Reg).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
assert(Clear:forall q,List.In q items ->Yaw(YcJ a ev)q).
{ intros q I b len c k0 Part Seg.
refine(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)b len c k0(or_introl(conj R _))Seg).
exists ev,rec;exact(conj(or_introl eq_refl)Part). }
pose proof(YsI x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as ReservedLog.
pose proof Xa as(_& (Act&_) &_&L88).
pose proof(YgEv a ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items
Act L88 ReservedLog Lay After Ext Clear)as Storage.
destruct(YuL a ev Ba Aa(Ready ev(proj1(proj1(proj1 Xa)))))as(H32&H64&Gas&Align&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(Y5R start a u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M Site Range Fetch Ma Nest Xa Ba Aa(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof(YR9 a u _ Ma Fetch(YgEg _ Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
2:{ destruct Foot as(_&_&_&Keep&_).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_).
refine(Y3s a u bs tx hp old Dom Byte Bl _ _).
- intros i OffBound;unfold Yj;apply Keep;left;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros q InOld.
assert(InAll:List.In q(items++(old++fresh)++warm)).
{ apply in_or_app;right;apply in_or_app;left;apply in_or_app;now left. }
split;[exact(proj1(proj1 Group q InAll))|].
intros bb len0 p Seg Cell;apply Keep;left;right;right;right;exists q,bb,len0;auto. }
destruct(YgEw a u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J Foot)as(next& (count&Result) &FloorNext).
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Theorem YiiV input ctxt s0 k head lower(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj5 head lower Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiT ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiR.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(List.In(w2n op)Ym5))as[InLog|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as((Bank&_) &Packet&_).
pose proof(proj1(YGv start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymp start pre Yb7 lower M(Yae guestAst _ s0 D)U Prior eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as Arena.
exact(proj1(YiiU start pre a b op M Site InLog Fetch Eq Bank Packet(Chains pre History On ltac:(lia))Arena Copy After E Pa)).
Qed.
End Simple.
End QcbN.
Module QcbO.
Import Qdo.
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
Import Qgf Qp6 Qee Qar Qko Qb0 Qan QaJ Qba QbV QaD Qa1 QaK QbO Qai QJ Qac Qfm QcbN Qwg Qjk Qiu QRr Qmq QcWR Qie Qid Qj3 QkG Qaa QaR QN QG Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QcX3 QQ.
Section Self.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma YiiW input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->Yax x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->P s ->P t/\Qdo.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Eq Sponge Before After Query Rt Cx(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&_)Store Time Fetch Run(prior& (rn&items&Facts) &Bound).
pose proof Facts as(_&_&_&_&R&_).
pose proof(Ycc x s Eq Cx)as Links.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Eq(Store ev rec tail Chain))as Old.
assert(Entry:Yaz s ev rec)by(change(Yaz(Yl s)ev rec);now rewrite Eq).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Eq Target)as T.
destruct(YiX0 input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items
D U Prior Site Fetch Run Time Entry Fr Gap Ix T Sponge Before After Work(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Place Cache)as(((next& (count&Result) &Floor) &_) &Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
Definition YiiX(op:word 8):Prop:=YiiT op/\w2n op<>71/\w2n op<>93.
Theorem YiiY input ctxt s0 k head lower owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yi5 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\Yax x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiX ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiT.
Proof.
intros D start U Prior Root Front Before After M Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)71)as[SelfOp|Other].
2:{ destruct(N.eq_dec(w2n op)93)as[Transient|Remain].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases(conj Other Remain))). }
unfold w2w in Fetch;rewrite Transient in Fetch.
destruct Stack as(ev&rec&Fr&Small&Gap&St).
destruct Pa as(prior& (rn&items&Facts) &Bound).
destruct(proj1(YiXx input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M(Yn _ _ _ _ _ _ Root At)After Fr Gap Small St(Ycc pre a eq_refl(proj2(Tables pre Lx)))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch E))as(next& (count&Result) &Floor).
exists next;split;[exists count,items;exact Result|exact Floor]. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
destruct(Tables pre Lx)as(Rt&Links).
unfold w2w in Fetch;rewrite SelfOp in Fetch.
exact(proj1(YiiW input ctxt s0 k lower head pre a b owns Live D U Prior(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query Rt Links(Heads pre History On ltac:(lia))(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Self.
End QcbO.
Module Qww.
Import Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import BBCopy Qp6 Qb6 Qar Qko Qes Qan QaJ Qba QbV QaF QbK Qaj QaD Qbx Qa1 QQ QaK Qku Qai QJ Qac Qah QcW2 Qfm QcbO Qwg Qov Qjk Qiu QlX Qie Qid Qx1 QeN Qkk Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition YiiZ(op:N):Prop:=((op=49 \/op=63 \/op=59) \/op=60).
Lemma Yiia input ctxt s0 k lower(head x a t:S)op(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->Yl a=Yl x ->YiiZ op ->(op=60 ->Yd9 a) ->w2n YG<=w2n bs ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbx.driver_prefix head x ->Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,t) ->P a ->P t/\(Qdo.account_snapshot a t bs tx).
Proof.
intros D start U Prior Site Begin Kind Ready Sponge(((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) &_) &
(Full&Floor&Own&Order0) &_&JournalAt)Visit Lx Store Time Fetch Run(prior& (rn&items&Facts) &Bound).
destruct(JournalAt Visit Lx a Begin)as(_&_&_&After& (e&rr0&aa&ak&_&_&_&L) &Core&_&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Yhq x a root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
destruct(Yil start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya4 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.
destruct(Yjv input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Ymz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 Xa)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy9 input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as GapKey.
destruct(YiWQ input ctxt s0 k a t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items
D Kind Ready Ba Site U Prior Sponge Order Nest Xa R Handles(proj2 L)Fetch Run Time GapKey After Work(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) (conj Place Cache))as(((next& (count&Result) &FloorNext) &_) &Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Definition Yiib(op:word 8):Prop:=YiiX op/\ ~YiiZ(w2n op).
Theorem Yiic input ctxt s0 k head lower(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj5 head lower Live ->mapped start ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yiib ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiX.
Proof.
intros D start U Prior Root Front Before After Fuel M Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(YiiZ(w2n op)))as[Kind|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
assert(Copy:w2n op=60 ->Yd9 a).
{ intro Need;exact(proj1(YGv start a pre(proj1 M)Site eq_refl(Fuel pre Prefix On ltac:(lia)History a op eq_refl At Fetch(or_intror(or_introl Need))))). }
exact(proj1(Yiia input ctxt s0 k lower head pre a b(w2n op)Live D U Prior Site eq_refl Kind Copy Front(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Simple.
End Qww.
Module QcbP.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import Qp6 QfM Qee Qar Qko Qes QBg Qan QaJ Qba QbV QaF QbK Qaj QaD Qbx Qa1 QQ QaK QbO Qai QJ Qac Qah Qfm Qww Qca1 Qwg Qjk Qiu QcWM QZe Qmq Qie Qpf Qid Qj3 QkG Qx1 Qaa QaR QN Qas QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section LoadRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yiid input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbx.driver_prefix head x ->Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->P s ->P t/\Qdo.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) &
(Full&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &_&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&WS&Work&Floor&_&Place&Cache&_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Begin Target)as T.
destruct(Yiew s bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))as(addr&high&prior&Low0&High&Second&Bound&Apart).
destruct Pa as(other&Was&_).
assert(addr=address).
{ pose proof Was as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first high prior Second Bound)as(inner&Prev&Reg).
pose proof Old as((w&i&Gaps&_&OldCache&_) &Loc&_).
pose proof(proj1 Cache)as Curr.
destruct(live_cache_unique s ws item w i Curr OldCache)as(-> & ->).
pose proof Prev as(_& (_&_&_&_&_& (h&os&fs&hot&Lay) &_&Ext&_) &_).
assert(Inner:forall r,List.In r inner ->Yaw(YZ item)r).
{ intros r I b len c size Part Seg.
pose proof(proj1(YCS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first inner r Ext I h os fs hot Lay))as Rq.
destruct(N.lt_ge_cases high(w2n b+len))as[Large|Small].
- exact(Apart h r(proj1 Lay)Rq(Reg r I)b len c size(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Curr Part)))))Seg).
- left;pose proof(Bound _(Reg r I))as Min.
pose proof(proj1(YIN s h r c size Rq Seg));lia. }
destruct(YiWt input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
ws item kb first(n2w 0)address high inner D Site Fetch Run X Fr Gap(proj2 L)U Prior Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After(conj Place Cache)Prev Gaps(Loc ws item Curr)Inner)as(Snap& (next& (rn&Data) &Fl) &_).
split;[|exact Snap].
exists next;split;[exists rn,inner;exact Data|intros q J;exact(N.le_trans _ _ _ High(Fl q J))].
Qed.
Definition Yiie(op:word 8):Prop:=Yiib op/\w2n op<>84.
Theorem Yiif input ctxt s0 k head lower owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yiie ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yiib.
Proof.
intros D start U Prior Root Front Before After Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)84)as[LoadOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj1(Yiid input ctxt s0 k lower head pre a b owns Live D U Prior(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End LoadRows.
End QcbP.
Module QcbQ.
Import QaU Qbk Qsk QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Import RegisteredStackPhrase Qat QaE QBF Qe5 Q9c QdH QaJ Qde QwG.
Import Qag.
Import Ast.
Import QN QT Qf5.
Local Opaque evaluate Yh dispatcher guestAst.
Import QNV Q7y QaD QkZ Qe0 Qki Qar Qdv QDg QiX Qa2 Qbu Qde Qeh QY QU Qaf.
Import Qb53 Qaqz QYr ProtectedGlobal.
Import Qb54 Qb58 Qb56 QxL Qb55 Qb57 Qhr QdY Qayf Qbx Qba Qa1 QbZ QaK FrameIterationWork Qgd.
Import panLang.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Qce QoF Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QCx QRU Qak QWe Quh Qb3x Qb3y QiR Qb49 Qb48 QoG Qtm Qzq QadK Qa8.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QbX Qrx Qhr Qkf QaM Qcc Qag Qay QhU Qa0 QbJ Qbc QdY QaC Qpq Qb5K Qb5L QmY QId Qcr QIq Qb5J QwM Qb57.
Import SiteTracker Qad QU.
Import panSem.
Import Qax QcG Qco Qmd QbL Qfl QfE Qao QaS QJ Qaf QN QT Qdm.
Import lemmas.
Import QamP Qan6 Qao9 Qan5 QanO Qd0 Qci QqX Qa84 QdI Qnq Qab Qpm QQ QdA QbL Qld QG Qll Qcs Qbt QaM Qc4 Qdx QcG Qow Qao Qi3 Qax Qau Qco QbI Qad QN QT QJ Qaf.
Import list.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qmd Qax Qco Qan6 QHP.
 
Definition Yiig(p:prog 64):bool:=QHP.invokes_name(strlit "set_storage")p.
Local Example driver_storage_heap_checks:YjY[]driver=true/\Yhm driver=true/\
excludes_site Yl1 Ymb driver=true/\
List.forallb(YaG Yiig writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Yiih {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached driver en p s ->Yiig p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct driver_storage_heap_checks as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached driver en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ynf driver en floor Code NoReset Yiig
Table Marks Pure Alloc p s Site Observer).
Qed.
End QcbQ.
Module Qwz.
Import Qdo QQZ QaA.
Import QcbP Qwg Qxr Qiu FirstDirectRows QeX Qa1 Qba Qac QcV0 Qje.
Import Qao SiteTracker Qae QcbQ Qaa.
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
Import Qp6 Qee Qb6 Qar QcbQ Qb0 Qes Qan Qn9 QaJ Qap QbV QaF QbK Qaj QaD Qbx QQ QaK QbO Qai QqQ QJ Qac Qah Qjk QlX Qmq Qie Qid QcWz Qj3 QkG Qx1 QaS QaI QaR QN QG Qqu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section StoreRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yiii input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbx.driver_prefix head x ->Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->code head=Yh ->YaJ lo(globals head) ->reached driver head YA s ->
(forall p r,Yaz s p r ->YH p ->w2n r+104<=w2n p ->Yw2 lower s p r) ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->P s ->P t/\Qdo.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) &
(Full&Stack&Owned&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Code Alloc At Cells EndTables Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &_&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Begin Target)as T.
pose proof(proj1(Yil start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yku x s bs tx msg fence first _(f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
refine(proj1(YiXq input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak address lo
D Site Fetch Run X Fr Gap(proj2 L)U Prior Links T Time(Cells ev rec(proj1 X)Fr Gap)Buf Before GapKey After
Old _ Res Sponge EndTables _ Pa)).
- destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros h site u args Handler Lex Here q Ptr.
assert(Mark:Yiig site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Yiih head u lo site Code Alloc(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Handler(Yac _ _ _ _ Lex)))Mark)as(top&Pt&Enough&_).
unfold Yo in Ptr;rewrite Ptr in Pt;now injection Pt as<-.
Qed.
Definition Yiij(op:word 8):Prop:=Yiie op/\w2n op<>85.
Theorem Yiik input ctxt s0 k head high owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->code head=Yh ->YaJ lo(globals head) ->Yi5 head msg owns ->YqA start lower ->
(forall x,Live x ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yiij ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yiie.
Proof.
intros D start lower U Prior Root Front Before After Code Alloc Query Light Runtime Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)85)as[StoreOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:YwX Live head a b high).
{ destruct Actual as(-> &Pc&NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_&_&_&_&_&Ready&_).
pose proof(YiiD start head a b Live high op 85 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1 Cases))))E StoreOp)as Cells.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj1(Yiii input ctxt s0 k lower head pre a b owns Live D U Prior(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E
Code Alloc At Cells(YhM y b _ _ _ _ _ _ _ _ _ _ _ _(Runtime y Ly)
(f_equal(@memory 64 _) (eq_sym F))(f_equal(@globals 64 _) (eq_sym F))
(f_equal(@memaddrs 64 _) (eq_sym F))(f_equal(@be 64 _) (eq_sym F)))Pa)).
Qed.
End StoreRows.
End Qwz.
Module QcbR.
Import QuO Qdo.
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
Import QeZ Qp6 Qtv QfL Qee Qb6 Qar Qko Qfa Qb0 Qes Qan Qn9 QaJ Qba Qap QbV QaF QbK Qaj QaD QjB Qbx Qa1 QQ QaK QbO Qab QjN Qku Qai QqQ QJ Qac Qah Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qmq Qie Qid QhD Qj3 QkG Qaa QaR QN QG QnR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section DestroyRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yiil input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbx.driver_prefix head x ->Live x ->YhW bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->
(forall p r,Yaz s p r ->YH p ->w2n r+104<=w2n p ->Yu3 s p r) ->P s ->P t/\account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) &
(Full&Stack&Owned&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Cells Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &Core&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Begin Target)as T.
pose proof(proj1(Yil start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yku x s bs tx msg fence first _(f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(proj2(Yil start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(Ca:YaM s ev rec tail).
{ destruct Chain as(Ev0&Cur0&Sp).
pose proof(f_equal(@globals 64 _)Begin)as G;change(globals s=globals x)in G.
unfold YaM;rewrite G;exact(conj Ev0(conj Cur0(Yie x s ev rec _(f_equal(@memory 64 _)Begin)Sp))). }
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&addr&inner&Place&Gaps&Loc&High&Rows&Sep).
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (top&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Pa as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YiXX s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Pa)as(keep&Start&Sub).
assert(Writers:YiY2 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep YA s lower).
{ refine(YiYR input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address keep lo
D U Prior Site Fetch Run Time Layout(proj2(proj2(proj2 L)))T Journal(Cells ev rec(proj1 X)Fr Gap)Before After Ca Nest X Ptr Buf Res(YsI x s bs tx msg fence first ev Begin Log)Work Loc _ _).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q(Sub q I)d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q(Sub q I)d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Before After
YA s t lower ev rec(path_mapped _ _ _ _ M Site) (proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcE s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Start Place)Writers Run)as(((reg& (count&Result) &Floor) &_) &Snap).
split;[|exact Snap].
exists reg;split;[exists count,keep;exact Result|exact Floor].
Qed.
Definition Yiim(op:word 8):Prop:=List.In(w2n op)Yn2.
Theorem Yiin input ctxt s0 k head high owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->YqA start lower ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yiim ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yiij.
Proof.
intros D start lower U Prior Root Front Before After Query Light Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)255)as[DestroyOp|Other].
2:{ refine(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest _).
destruct Cases as(((((Writer&NotLog) &N71&N93) &NoAccount) &N84) &N85).
unfold YiiR,Yfr in Writer;unfold Ym5 in NotLog.
unfold Yiim,Yn2;unfold YiiZ in NoAccount.
cbn[List.In]in Writer,NotLog|-*.
clear - Writer NotLog N71 N93 NoAccount N84 N85 Other.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|exfalso;apply NoAccount;rewrite<-W;solve[auto 6]|tauto]|]);contradiction. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:YwX Live head a b high).
{ destruct Actual as(-> &Pc&NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_&_&Ready&_).
pose proof(YiiD start head a b Live high op 255 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1(proj1 Cases)))))E DestroyOp)as Cells.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj1(Yiil input ctxt s0 k lower head pre a b owns Live D U Prior(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Cells Pa)).
Qed.
End DestroyRows.
End QcbR.
Module QcbS.
Import Qxr QcUz QcW QaE Qat.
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
Import QTY QbUw QbUx QbV1 Qb4M QbUv Qp6 QiE Qar Qhr QdY Qag QU Qsq QaJ FrameIterationWork Qba QbZ QayX Qwo QCC QaD Qbx Qd6 Qa1 QQ QaK Qab Qcr QJ Qac QcV0 Qiu Qx1 Qb5K Qaa QN QhQ QG Qaz Qbv Qfj Qae QbDb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Open Scope N_scope.
Import Qms QcbJ Qdo QcTk QcM Qas QaI Qbh QZ Qaq QY.
Import QaA QcbK QQZ QbUv.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition Yiio(s:S)lower:=
(YiiF L s bs tx lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->YHL(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YwX L s a b(lower-1) ->YdE L s a lower ->L a ->L b ->account_snapshot a b bs tx).
Lemma Yiip input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->YhA start pl ->w2n pl<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n tx ->
(forall b k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->Yiio head lower ->YiiG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M0 Visit Digit PL Key KeyGap LogEnd Sub(Finish&Other);split;[exact Finish|].
intros s t op At Fetch Miss Call Cut Edge Origin Seed Done.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
destruct(classic(Ykn op))as[Test|No].
- destruct(YgLf input ctxt s0 k s t op pl D M0 Site Test Fetch Call Digit(proj2 Seed))as(_&_&_&_&W).
refine(Y1B s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ _;apply W;lia.
- pose proof(proj2 Seed)as(ev&rec&Fr&Lo&Gap&Stack).
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+unfold w2w in Fetch;rewrite Hash in Fetch.
destruct(YgLV start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(_&_&Mem).
refine(Y1B s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x _ End Away _;apply Mem;[exact Away|lia].
+destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
2:{ exact(Other s t op At Fetch Miss No NotHash Not92(YgD1 s op No NotHash Not92 Miss)Call Cut Edge Origin Seed Done). }
unfold w2w in Fetch;rewrite Load92 in Fetch.
destruct(YKh input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)YA s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&GlobalsKept&Mem).
refine(Y1B s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YS5;lia|lia].
Qed.
End Readers.
End QcbS.
Module QcbT.
Import QcbK Qxr QcUz.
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
Import Qb4M QbV3 QbUv Qp6 QiM QfL Qar Qan Qba QaD Qa1 QQ QaK Qab Qai QJ Qac Qwg Qov Qjk Qiu QcVn Qaa QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcbS Qms Qdo QQZ QcN Qcu Qgf Qcr QiE QaJ FrameIterationWork Qaf QaA QY QiL QU.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition Yiiq(s:S)lower:=
(YiiF L s bs tx lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr ->evaluate(YA,a)=(None,b) ->lower<clock b ->YwX L s a b(lower-1) ->YdE L s a lower ->L a ->L b ->account_snapshot a b bs tx).
Lemma Yiir input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
(forall p k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p k ->owns p k) ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yiiq head lower ->Yiio bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root Front Sub Fuel Heads(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Cases E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)Yfr))as[Writer|Reader].
{ exact(Other a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YGv start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&_).
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max(proj2 Seed)Kind Fetch E)as(_&_&W).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
refine(YiTe a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros top addr H Lo End _ _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply W;lia.
Qed.
End Readers.
End QcbT.
Module QcbU.
Import QcbK QcbM Qsy QcbL QbZ QcW QcbR Qwz Qxr QeX QaS QaI Qar QcbP.
Import Qww Qce BBCopy.
Import QcbO Qj3 QcVs QZe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ BBCopy QbSB Qtv QbSA QbSD Qb6 Qdb Qav Qes Qn9 Qcx QbV QbK QcM QjN Qcw Qah Qca1 Qwv QrY QlX QZe Qie Qid QeN Qkk Qas Qau.
Import Qb4M QbV3 QbUv Qp6 QiM QfL Qar Qan Qba QaD Qa1 QQ QaK Qab Qai QJ Qac Qwg Qov Qjk Qiu QcVn Qaa QN QG Qae.
Import QcbS Qms Qdo QQZ QcN Qcu Qgf Qcr QiE QaJ FrameIterationWork Qaf QaA QY QiL QU.
Import QcbT QcbN Qxq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition Yiis(s:S)lower:=
(YiiF L s bs tx lower).
Lemma Yiit input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->Yi5 head msg owns ->Yj5 head lower L ->1<=lower ->YqA start lower ->YZL start lower ->code head=Yh ->YaJ 0(globals head) ->
(forall x,L x ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->Yiis head lower ->Yiiq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root After Sponge Before Query Fuel Pos Light LaunchReady Code Alloc Runtime Heads Chains Finish;split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)Ym5))as[InLog|Nonlog].
2:{ destruct(N.eq_dec(w2n op)93)as[Tstore|Not93].
2:{ destruct(N.eq_dec(w2n op)71)as[SelfOp|Not71].
2:{ destruct(classic(YiiZ(w2n op) \/w2n op=84 \/w2n op=85 \/w2n op=255))as[Read|Rest].
2:{ assert(Launch:List.In(w2n op)Yn2).
{
clear - Writer Nonlog Not71 Not93 Rest.
unfold Yfr in Writer;unfold Ym5 in Nonlog.
unfold YiiZ in Rest;unfold Yn2.
cbn[List.In]in Writer,Nonlog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply Nonlog;tauto|exfalso;apply Rest;rewrite<-W;solve[auto 9]|tauto]|]);contradiction. }
assert(CallKind:(w2n op=244 \/w2n op=250) \/ ((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245))).
{ clear -Launch;unfold Yn2 in Launch;cbn[List.In]in Launch;intuition congruence. }
destruct Edge as(pre&pc&Prefix&History&On&Iter&Again&Bound&Eq&Pc&NC).
pose proof(evaluate_clock _ _ _ _ E)as Le.
assert(Frame:Yl a=Yl pre)by(rewrite Eq;reflexivity).
assert(Cut:lower<=clock pre)by(rewrite Eq in Le;change(clock b<=clock pre-1)in Le;lia).
assert(AtPre:L pre).
{ destruct Seed as((Heap&Links) &e&r&Fr&Small&Gap&Stack).
split;[split|].
- exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Frame)Heap).
- exact(Ycc a pre(eq_sym Frame)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya5(Yl pre)e r);now rewrite<-Frame. }
subst a.
destruct CallKind as[Kind|Kind].
2:{ destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first L Root(fun z Hz=>ex_intro _ owns(conj(proj1(proj1(proj1 Hz)))Query)))as(Selected&Cr&WarmHead&_).
exact(YiiK input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b op owns
D U Prior Root Prefix(Yn _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut)
(Chains pre History On Cut)Fetch E ltac:(lia)Selected Cr WarmHead Query(proj1(proj1(proj1 AtPre)))Miss Writer Pc On Iter Again ltac:(lia)NC Kind(proj1(proj1(proj1 Done)))). }
exact(YiiJ input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b(w2n op)owns
D U Prior Root Prefix(Yn _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut)
(Chains pre History On Cut)Fetch E ltac:(lia)Kind(proj1(proj1(proj1 Done)))). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
assert(AtPre:L pre).
{ destruct Seed as((Heap&Links) &e&r&Fr&Small&Gap&Stack).
split;[split|].
- exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap).
- exact(Ycc a pre(eq_sym Eq)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya5(Yl pre)e r);now rewrite<-Eq. }
destruct Read as[Read|[LoadOp|[StoreOp|DestroyOp]]].
4:{ destruct Light as(_&_&Ready&_).
replace lower with(lower-1+1)in Ready by lia.
pose proof(YiiD start head a b L(lower-1)op 255 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E DestroyOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj2(Yiil bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
Cells(ex_intro _ prior(conj Live Floor)))). }
3:{ destruct Light as(_&_&_&_&_&Ready&_).
replace lower with(lower-1+1)in Ready by lia.
pose proof(YiiD start head a b L(lower-1)op 85 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E StoreOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj2(Yiii bs pl rows n bo arr tx log buf address msg fence first 0 input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
Code Alloc At Cells(Runtime b Done) (ex_intro _ prior(conj Live(fun _ _=>N.le_0_l _))))). }
2:{ unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj2(Yiid bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
assert(Copy:w2n op=60 ->Yd9 a).
{ intro Need;exact(proj1(YGv start a pre(proj1 M)
(Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Need))))). }
exact(proj2(Yiia bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b(w2n op)L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Read Copy Sponge
Active Prefix AtPre Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite SelfOp in Fetch.
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
destruct Seed as((Heap&Links) &_).
pose proof(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap)as Reg.
exact(proj2(YiiW bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1 Reg) (Ycc a pre(eq_sym Eq)Links)Active Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite Tstore in Fetch.
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
destruct(Heads pre History On ltac:(lia))as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
destruct(Y91 a bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(items&Rows&_).
destruct Seed as((_&Links) &e&r&Fr&Small&Gap&Stack).
exact(YiWA input ctxt s0 k a b e r bs pl rows n bo arr tx log buf msg fence first first(n2w 0)address lo items D M(Yn _ _ _ _ _ _ Root At)After Fr Gap Small Stack Links Rows Fetch E). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(proj1(YGv start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymp start pre Yb7 lower M(Yae guestAst _ s0 D)U Prior eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as Arena.
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
exact(proj2(YiiU bs pl rows n bo arr tx log buf address msg fence first lo start pre a b op
M Site InLog Fetch Eq Bank Packet Store Arena Copy After E(ex_intro _ prior(conj Live Floor)))).
Qed.
End Readers.
End QcbU.
Module QcbV.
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
Import Qla QhD QBv Qp6 Qas Qar.
Open Scope N_scope.
Section Pin.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=F)).
Lemma Yiiu s ws kb X:w2n tx<=lo ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->P s ->exists item,Ydu(item,(lo,address))s bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Low(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YiXX s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Prior)as(keep&Start&Sub).
exists item;split;[exact RT|].
exists item,address,keep;refine(conj Cache(conj Gaps(conj Disjoint(conj High(conj _(conj _(conj eq_refl eq_refl))))))).
- unfold Yss;cbn[fst snd];now rewrite N.max_r.
- intros q I;exact(Away q(Sub q I)).
Qed.
Lemma Yiiv t ws kb X item:Ydu(item,(lo,address))t bs pl rows n bo arr tx log buf msg fence first ws kb X ->P t.
Proof.
intros(_&it&addr&keep&_&_&_&_& (reg& (count&Result) &Floor) &_&_&Eq).
change(addr=address)in Eq;subst addr.
exists reg;split;[exists count,keep;exact Result|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_r _ _) (Floor ptr Registered)).
Qed.
End Pin.
End QcbV.
Module QcbW.
Import QcW QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QeZ Qnk BBCopy BBPc QkL QfL Qar Qdz Qav Qes Qan QaJ QcW FrameIterationWork Qba QbZ Qak QbV QbK Qaj QcM Qbx Qa1 QQ QaK QbO Qcg Qab Qai Qcw QaE Qcr QqQ QJ Qac Qah QcW3 Qjk Qiu QeX QcWN QcWP Qq0 QlX QcWS Qie Qid QcWT QcWY QtC QcX0 QcX1 Qj3 QcX3 QcVX Qaa QaI QaR QN QG Qat Qaz Qcu.
Import QcXK Q0Y QpG Qtv Quz Qku QnR QjN Qh8 Qrs Qmq Qee Qkq Qtf QcXM Qsy QcR1 QhD QcVd QkG Qn9 QjX QeN QcXg QcOV QcXs QcY0 QjE Qd3.
Import Qla Q7i QtS QcbV Qwg QcbR QcV0 Qp6 Qxr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition Yiiw(head:S)(lower:N)(Live:S->Prop):=forall x y,live_history Live head x ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbP(dec_clock x)y j ->P y).
Theorem Yiix input ctxt s0 k head high owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n tx<=lo ->Yi5 head msg owns ->YZL start lower ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yax x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->Yiiw head lower Base ->YiiP bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yiim.
Proof.
intros D start lower U Prior Root Floor Query LaunchReady Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
split;[exact(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)|].
intros pc b a At E F CutEnd(End&Pc&NC)Pa Miss op Fetch Stack Rest Cases.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Heads pre History On ltac:(lia))as Head.
assert(Old:Yro start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains pre History On ltac:(lia)))))). }
assert(Writer:List.In(w2n op)Yfr).
{ clear - Cases;unfold Yiim,Yn2 in Cases;unfold Yfr.
cbn[List.In]in Cases|-*;tauto. }
destruct(YaL YI YU(dec_clock pre))as(j&W).
destruct(YiZx input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first owns Live
D Root U Prior Query Tables LaunchReady pre y j Prefix On Run Enabled(N.lt_le_incl _ _ Time)W Lx Ly Old Head
pc b op(NC j)Pc(Yn _ _ _ _ _ _ Root At)Fetch E End Rest Writer Cases)as(_&_&ws&kb&X&Bundle&Preserve).
destruct(Yiiu bs pl rows n bo arr tx log buf address msg fence first lo a ws kb X Floor Bundle Pa)as(item&Pin).
exact(Yiiv bs pl rows n bo arr tx log buf address msg fence first lo b ws kb X item(Preserve _ Pin)).
Qed.
End Launch.
End QcbW.
Module QcbX.
Import QcbK Qdo Qaf QcW QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QeZ BBCopy BBPc QkL QfL Qar Qdz Qav Qes Qan QaJ QcW FrameIterationWork Qba QbZ Qak QbV QbK Qaj QcM Qbx Qa1 QQ QaK QbO Qcg Qab Qai Qcw QaE Qcr QqQ QJ Qac Qah QcW3 Qjk Qiu QeX QcWN QcWP Qq0 QlX QcWS Qie Qid QcWT QcWY QtC QcX0 QcX1 Qj3 QcX3 QcVX Qaa QaI QaR QN QG Qat Qaz Qcu.
Import QcXK Q0Y QpG Qtv Quz Qku QnR QjN Qh8 Qrs Qmq Qee Qkq Qtf QcXM Qsy QcR1 QhD QcVd QkG Qn9 QjX QeN QcXg QcOV QcXs QcY0 QjE Qd3.
Import Qla Q7i QtS QcbV Qwg QcbR QcV0 Qp6 Qxr QcbW QcYL QcY9 Qxq Qje Qnk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Theorem Yiiy head lower(Live:S->Prop)start:mapped head ->w2n tx<=lo ->Yian start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->Yiiw bs pl rows n bo arr tx log buf address msg fence first lo head lower Live.
Proof.
intros M Floor Actions Heads Chains x y History Prefix On Run Enabled Time Lx Ly Px j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YVa x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Px). }
destruct(YaL YI YU(dec_clock x))as(cost&Work).
pose proof(YP _ _(proj1 M)_ _(Yck head x Prefix))as Code.
pose proof(YBJ(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:Yro start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)as(_&_&_&ws&kb&X&Bundle&Preserve).
destruct(Yiiu bs pl rows n bo arr tx log buf address msg fence first lo x ws kb X Floor Bundle Px)as(item&Pin).
destruct(Preserve _ Pin)as(w&k&Y&Post).
exact(Yiiv bs pl rows n bo arr tx log buf address msg fence first lo y w k Y item Post).
Qed.
Theorem Yiiz head lower(Live:S->Prop)start:mapped head ->Yian start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->YiiF Live head bs tx lower.
Proof.
intros M Actions Heads Chains x y History Prefix On Lx Run Enabled Time Ly j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YdX x x y bs tx Same(Yjd x bs tx)). }
destruct(YaL YI YU(dec_clock x))as(cost&Work).
pose proof(YP _ _(proj1 M)_ _(Yck head x Prefix))as Code.
pose proof(YBJ(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:Yro start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)as(_&_&Snap&_).
exact Snap.
Qed.
End Launch.
End QcbX.
Module QcbY.
Import Qcr QuM.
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
Import QaA QcI Q8N QbT Qar QT QU Qca QkD Qba QaF QaD Qbx Qa1 QaK Qcg Qai Qeg QJ QaV Qac QtZ Qfm QeT QcTZ Qiu Qq0 Qie Qca8 Qb4 Qe9 Qct Qaa QN Qb52 QG Qaz Qcu Qb6 QcV0 QZ1 QYU Qp6 QQ Qah Qc0 Qaj Qab Qaf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem Yij0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x(packet:word 64) (Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->YcW launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->live_history Live head x ->Yam Yap x=true ->lower<clock x ->
(forall a,Live a ->Ycl a) ->
(forall address,YGp head tx log address ->YiTb head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live) ->forall t before,Yiey x t before bs pl rows n bo arr tx log buf msg fence first ->Ys9(w2n packet+96)t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Base Before Hist On Time Placed Edges t before Get.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
assert(Seed:exists address,YGp head tx log address).
{ refine(Yif6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_).
intros depth dispatch ended v.
exact(YiP5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address&Seed).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Tm:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YD QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S B E L;exact(U p x0 f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(P tag x0 sp fp S ltac:(lia))).
destruct(YdAJ input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U1 P1 Entry Tm Active Group Call)as(en&mid&rv&h&last&result&_&_&_&Visit&_&_&_&Tables).
pose proof(YXh sys h head(YP _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ Site Visit)(Yn _ _ _ _ _ _ Site Head))as Eq;subst h.
pose proof(Yew3 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)
(Tables Quiet) (fun _ _ H=>H)Base Seed)as Init.
apply Get;exists address.
exact(YiTc head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry Head))Base Before(proj1(proj2(proj2 Seed))) (proj1(proj2 Seed))Init Placed(Edges address Seed)x Hist On Time).
Qed.
End QcbY.
Module Q5E.
Import Q2G QX2 Qvm Q29.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Import Qqw QeE QcF.
Definition Yij1(u:state 64 HostMemory.HostMemory)bs arr:=Yih9 u bs arr/\exists dir,YlM u dir/\
((forall buf tab,FLOOKUP(globals u)YbC=Some(ValWord buf) ->FLOOKUP(globals u)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->YhcW u u bs arr) /\
(forall buf,FLOOKUP(globals u)YbC=Some(ValWord buf) ->forall hp w q,Yo u hp ->YbX u hp w q ->YiK bs buf q).
Lemma Yij2(u v:state 64 HostMemory.HostMemory)bs arr:Yl v=Yl u ->Yij1 u bs arr ->Yij1 v bs arr.
Proof.
intros Frame(Saved&dir&Layout&Header&Order).
split;[exact(YihA u v bs arr Frame Saved)|].
exists dir;split;[exact(Yhcn u v dir Frame Layout)|split].
{ intros Bound;refine(YhcY u v u v bs arr Frame _ _).
- now rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u).
- apply Header.
intros buf tab;specialize(Bound buf tab).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Bound;exact Bound. }
intros key Name hp w q.
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Name.
change(Yo(Yl v)hp ->YbX(Yl v)hp w q ->YiK bs key q).
rewrite Frame;exact(Order key Name hp w q).
Qed.
End Q5E.
Module Q2I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
 
Theorem Yij3(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->forall x,Qbx.driver_prefix s x ->Yam Yap x=true ->lower<=clock x ->live_history L s x/\L x.
Proof.
intros M Owned Room Init(Finish&Other)iterState Past.
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y)ev rec);now rewrite E]]]]. }
induction Past as[|pre y Prefix IH On0 Iter];intros On Cut.
- split;[exact(Yi0R L s)|exact(Lf s(Yc0 s)eq_refl Init)].
- destruct(YeL _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(IH On0 ltac:(lia))as(History&Old).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
enough(NextLive:L y)by exact(conj(history_next L s pre y History Prefix On0 Iter Old(fun _=>NextLive))NextLive).
destruct(YbMV driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Origin:YdE L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]).
*exfalso;destruct(YeL _ On)as(w&Guard&Pos&_).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*eapply(Lf fin);[reflexivity|exact Next].
+set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(YeK a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
eapply(Lf out);[reflexivity|exact Next].
Qed.
End Driver.
End Q2I.
Module Q2o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qhr QdY QIq QU Qb8n QhU QaJ FrameIterationWork QQ QcH QaK Qab Qcr QcVg Qms QcVh QkN QcN QiL QcGC Qaa QN Qcu.
Import Qqb QMv QwM Qqz QcVm Qid QcZA Qdz Qac QiG QcYt QbF QaA Qar QcYu QfO QcZD QcZF Qxq Qb4G QcZI QOZ QHa QJ Qao QaF QcZJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
 
Definition Yij4(s:state 64 F)lower:=forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->lower<=clock ep ->forall frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames ->YyO a dir(w2n tx).
Theorem Yij5 s lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbO bs tx log bo arr floor ->
(forall a,YdE L s a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->Yij4 s lower ->
(forall a,reached driver s Ybu a ->Ybt a log ->YE6 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybu) ->YiVl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Cover Bounds Storage Sites Publish(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Yevr a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Storage a Origin)as(frames&Head).
pose proof(Sites a b At Done E Cut Origin(conj Ga Sa)ep Epi Time frames Head)as Keep.
destruct(Y97 a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:YjM a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]. }
exact(Yiba bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(Yibg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K))
(Yicp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMN ep b Run)].
exact(YiVU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b(YQ _ _ _ _ Epi Ma)Owned Room Run Ge).
- assert(Restore:Yics ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfN).
{ intros q args site ls rt rv z Hit Here Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yid1 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed.
destruct Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yid2 bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YQ _ _ _ _ Epi Ma)Bounds Seed(YfgK ep site call eq_refl(@YidD F ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0C a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybu YfN ep Path(Publish a At Names))as All.
exact(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path(Yict ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfN(YQ _ _ _ _ Epi Ma)Cover Room Bounds Restore)All).
Qed.
End Driver.
End Q2o.
Module QcbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QT QU QbF Qjn Qan QQ QcH Qab Q6C QJ QaV Q19 Qwh QcN QiL QcGC QiI QcGG Qaa QHM QG Qae Qcu Qad QdB.
Open Scope N_scope.
Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yij6:=forall call site fin hp ptr len value,reached root entry(Yi guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb6 20 owns key) ->reached(Yi guestFn_set_code)call YiJ site ->Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->evaluate(YiJ,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yah owns hp top) ->Yax site ->reg fin(Yah owns hp top) /\Yax fin.
Theorem Yij7 start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->Yij6 ->forall call fin ptr len value,reached root entry(Yi guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb6 20 owns key) ->Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,call)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg call owns/\Yax call ->reg fin owns/\Yax fin.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links).
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfsy call fin hp len _ _ _ value Mc Ptr Max Len(Yft1 start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpy call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Ylx _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yax site).
{ refine(YMZ call site bs tx msg fence first hp top owns hp 0(w2n YG)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Low High _;exact(Mem a Low High). }
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group L)as((Gr&Cat) &Keep).
split.
- refine(Ygb last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(YdY last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- exact(Ycc last fin Last Keep).
Qed.
End Hash.
End QcbZ.
Module Q4G.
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
Import QaA Qgf Qar QT QFQ QFt QU Qdz QbF QQ Qab QdB QJ QaV QCY Q2T QcN QiL QZJ QKZ Qae Qbo QaW QCI Qcu.
Open Scope N_scope.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Theorem Yij8 {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->Ybt en log ->YbO bs tx log bo arr floor ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yax u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg v/\Yax v) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\Yax s).
refine(YZX en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YtM s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R&W).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyK en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yx8 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym9 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YidZ u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YXE tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YXE;cbn[List.In];tauto)ltac:(unfold YXE;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
exact(conj Rt L).
+exact(Clear u v value At R W Eval ltac:(lia)).
Qed.
End Q4G.
Module Q4B.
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
Import QaA QgJ Qgf QgK Qar QY QT QSL Qdz QbF QdI QZ QQ QYS Qab QaV Qac QCY Q4p Qwh Q4A QcN Q38 QiL QYI Qaq Qaz QaQ Qae Qbo QaW QCI Qcu.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation mark:=(Yi guestFn_htab_set).
Local Abbreviation make_key:=(Yi guestFn_sk_make).
Local Abbreviation del:=(Yi guestFn_jdel).
Theorem Yij9 {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->Ybt en log ->YbO bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgJ.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlR;lia).
set(P:=fun s:state 64 F=>reg s/\Yax s/\Yj s tx 32=Yj en tx 32).
enough(Result:P t)by exact(conj(proj1 Result)(proj1(proj2 Result))).
refine(Yhq1 en t P ret Map Run _ _ _(conj Init(conj Links eq_refl))).
- intros s z E(R&W&Cell);split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycc s z E W)|change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YtM s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;exact Cell].
- intros b u v value Kind At Eval(R&W&Cell).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym9 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhq5 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(Yidb en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjw u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhq4 u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMZ u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YXD en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Yida u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia|lia].
Qed.
End Q4B.
Module Qcba.
Import QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QU Qdz QbF Qjn Qan Qaj QQ QcH Qab Qai QbLG QdB QJ QaV QXE QYv QcbZ QCY Q2T QcGN QcN QiL QcGC Qic QcGF Qaa QHM QG Qae QaW QdX Qcu Qad QDD Q4G Q4B Qaz Qob.
Open Scope N_scope.
Import alignment.
Import QZ QY.
Lemma YijA {F}(entry call:state 64 F)msg ptr(watch:word 64->Prop) (owns:word 64->N->Prop):watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key/\Yb6 20 owns key) ->Yhpt entry msg watch call ptr ->exists key,Ya call(strlit "addr")key/\Yb6 20 owns key.
Proof.
intros WatchMsg(key&AtEntry&OwnedKey)Origin;exists key;split;[|exact OwnedKey].
destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k0&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address.
Qed.
Theorem YijB input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Ybt entry log ->YVi root ->Ygl start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->Yij6 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(wide:=Yah owns hash top).
set(bytes:=w2n stop-w2n packet).
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(Good:=fun x=>reg x/\Yax x).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb6 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(Yfsu site Good tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init Links)).
- intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtM x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb6 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YYp hash top hash 32 Al(Ylx _ _) (N.le_refl _)Fit a W). }
pose proof(YlU root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidZ x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y5a tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y5a;cbn[List.In];tauto)ltac:(unfold Y5a;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
exact(conj Rt L).
- intros body x out v Kind Visit K(R&Prev)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct Kind as[->| ->].
2:{ pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YlU root entry _ x log(proj1 M)Stable To J)as Names.
refine(Yij8 x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room Names Geo _ R Run ltac:(lia)Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo7 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YlU root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(Yij9 u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room Ju Geo Buf0 KeyEnd Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as Get.
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygl start(Yi guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;left;exact(Base _ _ B)).
exact(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(YiVF _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Qcba.
Module QWA.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q2P Qdz Qav QbF Qan Qaj QQ Qai QdB QJ QMv Qcba QcbZ QwJ QiI QN QG Qaz QdX.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Theorem YHI input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Ybt en log ->YVi root ->Ygl start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->YE6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected root.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names Stable Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(YqH x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb6 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
pose proof(YijB input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Bounds Names Stable Origin Root Room)as Hashed.
destruct(Yij7 root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start M(Qav.Yae _ _ _ D)Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Hashed
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Rt&Ct) &Lt).
exact(conj(conj(YdY fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End QWA.
Module Qcbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP Qlz Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 F=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yo x hp ->w2n hp<=w2n Yz ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&_&T&Fm&M&End&_).
unfold Yo in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(Yuc a x h dir parts records zones(eq_sym E)Dir)|].
change(Y46(Yl x)h dir parts records zones(w2n tx) /\
FLOOKUP(globals(Yl x))(Yag false)=Some(ValWord(Yx index)) /\
YaB(Yl x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbx.driver_prefix s x ->live_history L s x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygb x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeL _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiTY driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdE L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcQ(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (YnB dir(w2n arr+128) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(YjN(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(YeK a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(YnB dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YwX L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjN(dec_clock pre)out pc)out eq_refl Next)
(YnB dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)).
Qed.
 
Theorem history_reads_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->YicB L s dir(w2n tx)lower(w2n arr+128)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)as(hp&_&_&_&_&H&Cap&_&Words).
destruct Bound as(h&ps&rs&zs&ix&Ptr&Frozen&Cover).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower ->Limit s ->forall x,live_history L s x ->Yam Yap x=true ->lower<clock x ->forall b len,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->forall p,YB b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YBg L s dir(w2n tx)lower(w2n arr+128)sel M Seed(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qcbb.
Module Qcbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ QgJ QgK Qag Qa7 QayX QCC Qaz Qbv QbDb Qfj Qlz Qxr QcUz.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 F=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n arr+128<=floor ->
(forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->YHL(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->YhA start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ykn op))as[Ar|Ar].
{ destruct(YgLf input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLV start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgD1 a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YKh input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[unfold YS5;lia|lia].
Qed.
End History.
End Qcbc.
Module Qcbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ.
Import Qcbc QcVn QiM QfL Qdb Qov BBCopy Qlr Qjk Qai Qan QaF Qaj QiC.
Import QeZ QcL5 QcL6 QbNt QY QbAa QZ QbV Qzt QrY QHx Qb0 Qav QbO QbK Qau Qcw Qes QbSB Qlz Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
 
Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n arr+128 ->w2n arr+128<=floor ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfr))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Ym5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) &
((_&Full) &Floors&_) &_).
assert(Chain:YaM pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YMl(Yl a)ev rec l)by(rewrite Eq;exact(Yg1N pre ev rec tail l Fr Inv)).
pose proof(Yi2z pre a ev msg rec l(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YGv start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymp start pre Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 a)by(change(Y8(Yl a));now rewrite Eq).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YGi a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YMl a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2w start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YGv start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qcbd.
Module Qcbe.
Import QaR.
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
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 QaJ FrameIterationWork Qba QaD Qa1 QaK QbO Qcr Qce QJ Qac QfO Qcbd QYw Qms Qjk Qiu QcJm QcVX QcN QiL Qaa QN Qaq Qas QG Qaz Qae Qcu Qad.
Import Qlz Qfo Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Lemma history_journal_words a b:Y7 a bs tx msg fence first sel ->Y37 bs arr tx msg fence first dir a ->w2n(YE bs)+64<=w2n arr+128 ->w2n log+YJ<=w2n arr+128 ->
(forall x,w2n arr+128<=w2n x ->w2n x+8<=w2n tx ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Max&Frozen&_&Span)Key End Words.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl) (Yic3 a bs arr tx msg fence first dir sel(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound)Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End Qcbe.
Module Q98.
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
Import Qjh QaA QHV Qb6 QZl QT QU Qan QgB QbS Qxn Qai QJ Qgl QcOi QnS Qaa Qbh QaI QaR QN QG Qbo QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t).
{ refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\frozen O bs s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya4 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Ytw u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Q98.
Module Qcbf.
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
Import Qee QbgQ QL9 Qfa Qb0 Qan QaJ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah Q98 QTG QUV Qaa QaR QN Qaq QkC Q7L QG Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_selfbalance_cell input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->w2n YG<=w2n bs ->forall owns,Y7 a bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->w2n addr+8<=scratchStart ->
(exists p len,owns p len/\YB p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcE a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(YUL a ev rec addr Fr Gap St Top)as(Clear&Hand&LiveCell).
refine(YVP YA a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yy _)E)LiveCell)as I.
destruct(YfP bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD YA a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y1Y stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Yi5V a h en ev(YRf a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFg ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfp a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeX en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YIW input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJy en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
pose proof(Yi5W a en bs tx msg fence first owns Tabs Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re addr(conj AddrLo Piece))as Kept.
exact(YXw z ev rec addr _ Top Stack(eq_trans Kept(proj2(proj2 Q)))).
Qed.
End Qcbf.
Module Qcbg.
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
Import QeZ Qgf QfL QiE Qee Qar QY QU Qdz QdW Qb0 Qan QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qai Qcr Qce QJ Qac Qah QfO Qlz Qcbe Qcbf Qms Qjk Qiu QRr Qmq Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qa8 Qaz Qae Qcu Qad.
Import Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16).
{ intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybj a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybj,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yvn a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfP bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End Qcbg.
Module Qcbh.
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
Import Qmf QaA QaB Qjt QbHN QbW3 QbN7 Qar QY QT Q2P QU QC1 Qcx QZ Qap QaF QQ QbO QSw Qbl Qac Qby QiI Qbm Ql9 QaR QN Qaq Qas QcY QhO Qae Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Lemma YijC {F}(s t:state 64 F)ev r hp addr ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
intros p len x Own Cell.
refine(eq_trans(f_equal(fun z=>memory z x)(eq_trans EndFrame Inner))_).
exact(proj1(proj2(YfyR en fin bs tx msg fence first r hp addr(n2w 1)rv owns BsR TxR MsgR Men(Yhg s en bs tx msg fence first owns eq_refl Init) (or_introl S152)
(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall))p len x Own Cell).
Qed.
Lemma YijD {F}(s t:state 64 F)ev r hp addr c ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yi guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YJj YY5 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YJj YY5 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)EndFrame)_).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJj eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc5 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(eq_trans(f_equal(fun z=>memory z x)Inner)_).
exact(YijC en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(Yhg s en bs tx msg fence first owns eq_refl Init)p len x Own Cell).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;reflexivity.
Qed.
Lemma YijE {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\
forall p len x,owns p len ->YB p len x ->memory t x=memory s x.
Proof.
intros M Original Name C0 E owns Rt.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
{ destruct(QbW3.YgNo s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more&Final&Sub).
exact(YdY t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(YijD en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(Yhg s en bs tx msg fence first O eq_refl RO)p len x(or_introl Own)Cell).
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
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
 
Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch(s:state 64 F):=memory s addr=memory origin addr/\
exists owns,Y7 s bs tx msg fence first owns/\QxJ.tracked owns bs addr.
Lemma watch_forward s t:YeT s t bs tx msg fence first ->memory t addr=memory s addr ->read_watch s ->read_watch t.
Proof.
intros Pass Eq(Prev&owns&R&Low&p&len&O&Cell).
destruct(Pass owns R)as(more&T&Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:Yl y=Yl x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(YuG x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->Yln x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(YVx x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:w2n addr+8<=scratchStart ->Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->Ya5 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(YgNp stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(Ytj stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.
Theorem history_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->let Rows:=read_watch h bs tx msg fence first addr in(ext=true ->forall en z v aa ak,reached QG.entry_call start(YA7 ext)en ->lower<=clock z ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YA7 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya5 z ev rec/\Rows z) ->Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(watch_operand h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(watch_frame h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(watch_operand h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(watch_stack h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(watch_stack h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxE u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K&owns&R&Tr).
destruct(YijE u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)K). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(watch_frame h bs tx msg fence first addr last l3 Ft).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:Ya5 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia)Ben Kaddr Body RowsE).
- assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(Y6T input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_&owns&R&Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia)Sponge _(or_introl(or_intror(conj Hi Fit)))Kaddr(proj1(proj2(proj2(proj2 Ben))))owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct(path_mapped _ _ _ _ Ms Next)Fr(Yh7 z u6 ev rec eq_refl(proj1 HZ))Tail Lf(watch_frame h bs tx msg fence first addr z u6 eq_refl(proj2 HZ))).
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
Import Parameters.
Import panLang.
Import Qeb QaA QgJ Qbe QaB QEG QT Q2P QU Qbc QbHO QdI Qbg QMS Qr1 QQ QcH Qaw QSw Qab QbB Qah Q5O QiI Q0O QaI QaR QN Qaq Qaz QaQ Qam QaW Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Theorem history_code_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\
forall ptr len a,owns ptr len ->w2n buf+64<=w2n a ->YB ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YSB s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSB s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgT entry z bs tx msg fence first O(Yhg en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf5g u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(Yhg z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(YdY t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YSB mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold YB in Cell;lia.
Qed.
End Qcbj.
Module Qcbk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Q98 Qaa QaI QN QG Qaz Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n(YE bs)+64<=w2n addr ->read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Hi Fit Run origin addr Above Watch.
assert(Mode:Yd6 ex bs tx target)by(left;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQD(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target(or_introl(or_intror(conj Hi Fit)))Kaddr(conj RMen(conj(Yi9 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya4 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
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
End Qcbk.
Module Qcbl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI QbZv QbHN Qpi Qar Qe0 QY QU Qav QcA QbK Qaj QnW QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai QJ Qac Qcbi Qcbh Qbm Qaa QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\read_watch h bs tx msg fence first addr t \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\read_watch h bs tx msg fence first addr u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Lim Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgWH h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(watch_operand h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(Qcbi.watch_frame h bs tx msg fence first addr l3 t F3(Qcbi.watch_stack h bs tx msg fence first addr Yfe u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf W3)). }
apply(Ygc h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPp h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfe 2 _ Cc M3 B3 E Lf). }
pose proof(Qcbi.watch_stack h bs tx msg fence first addr Yfe u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I W3)as W4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first Yfe 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YfhA u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGV u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysz Yfe u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc5 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGV,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
destruct W4 as(Prev&owns&R&Tr).
destruct(YijE u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(Post&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End Qcbl.
Module Qcbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QZI Q8z QbVl Qo3 Qpi Qe0 QY QT Qnj Qh7 QbHZ QZ QbK Qye QaU Qgv Qbn Qqv QQ QbO QeF Qi2 Qxn Qab Qao QJ Qbu Qah Qcbi QTG QN QkC Qdv QG Qd3 Qae Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->read_watch o bs tx msg fence first addr t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Lim W;refine(watch_forward o bs tx msg fence first addr x t _(Low addr Lim)W).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Ytw x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
Qed.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Lim:w2n addr+8<=scratchStart.
Definition history_copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma history_buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yh ->history_copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->history_copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ykm _(YjV 6)(Yi guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPt x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeX x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(YfhD x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YiV x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold YmO in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YXw z ev rec addr _ Lim(proj1(proj1 Jz)) (eq_trans(Low addr Lim)(proj2(proj2 Cell)))).
Qed.
Lemma history_copy_end(x z:state 64 F)r:mapped x ->history_copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->history_copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=history_copy_end_inv).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YUg h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yem s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(history_buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytp y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysz copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y1Y copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1(YUL y ev rec addr Fr Gap(proj1(proj1 I))Lim))K R Lf).
Qed.
End Window.
End Qcbm.
Module Qcbn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjt QZI QbHY QbSJ QbSO QbSP Q8z QbY9 Qar QY QT QU Qkd Qnm Qh7 QUU Qan QZ QbK Qaj QaU Qgv Qqv QjX Q7x QQ QbS Qa6 QbO Qab Qai Qao QJ Qah Qcbi Qcbl Qcbm Qcbk QTG Qbm Qaa QN QG Qd3 Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yd9 h ->Yak bs tx ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n(YE bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Above Lim Init Run Good Low.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(history_copy_charge input ctxt s0 k YxI h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Lim Init Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(YXw t ev rec addr _ Lim(proj1(proj1(proj1(proj2(proj1 Done)))))(proj1(proj2 Done)))). }
unfold YxI in S,Rx.
destruct(YkV _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y9A x last o M E Good). }
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBL x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc5 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(history_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Lim WatchX)as WatchY.
destruct(Y5c start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygc h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaK in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh1 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgT6 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3Q input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YzX fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yi guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(Qcbi.watch_frame h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
pose proof(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body h addr Above WatchEn)as WatchZ.
pose proof(YXw z ev rec addr _ Lim(proj1(proj1 Jz)) (proj1 WatchZ))as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y66 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(Y8E h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(history_copy_end h root stack ev rec tail l bs tx msg fence first addr N Lim u fin r(path_mapped _ _ _ _ Mh Next)
(conj(Yjq z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(Yjq fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last)
(cellP_data fin t ev rec addr _(f_equal(@Yy _) (eq_trans F Ft))Field)).
Qed.
End Qcbn.
Module Qcbo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjt Qb6 QbSI Qfa Qes Qan QaJ Qaj Qqv QdE QQ QbS QbO Qbk Qfq Qab Qai QJ Qcbi QTG QUV QeN Qaa QN QGf QG QUU Qcbk Qaz Qa6 QZ Qad.
Import BBCopy QaF Qac QbK Qcbn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd9 s) ->Yad s ev ->reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yak bs tx ->forall addr,w2n(YE bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch s bs tx msg fence first addr s ->memory t addr=memory s addr.
Proof.
intros D start Kind Copy Buf At U V Floor N X0 R0 Ix L Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcE s ev rec St)as Lo.
intros Order addr Above Lim Watch.
destruct(YUL s ev rec addr Fr Gap St Lim)as(_&Hand&_).
assert(Byte:List.In op YA5)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
refine(YVP YA s s t ev rec op addr Byte(reached_root _ _)Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Site Eq Run Good.
pose proof(Qaa.Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Call Run)as Ty0.
assert(Ty:lower<=clock y)by lia.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(Init:read_watch h bs tx msg fence first addr h).
{ destruct Watch as(_&owns&Rw&Tr).
split;[reflexivity|exists owns;exact(conj(Ya4 s h bs tx msg fence first Eq owns Rw)Tr)]. }
destruct Kind as[Kind| ->].
2:{ pose proof(Copy eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yd9 h).
{ intros child A;change(Yyk(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
exact(proj2(history_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Visit Rh Order BufH Bh Floor U V Above Lim Init Run Good Ty)). }
assert(I:rj_inv h ev rec tail l bs tx msg fence first y).
{ destruct Kind as[->|[->| ->]].
*exact(YfgD input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfgC input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfgi input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
}
refine(YXw y ev rec addr _ Lim(proj1(proj1 I))_).
transitivity(memory h addr);[|exact(f_equal(fun x=>memory x addr)Eq)].
destruct Kind as[->|[->| ->]].
- refine(proj1(history_account_tail input ctxt s0 k _ YCF Yj7 false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_balance_shape(proj1 account_tails_checked)YyG Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ Qjt.hash_tail Yj7 false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodehash_shape(proj2 account_tails_checked)YyG Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ size_tail YBz true h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit Lim Init Bh Floor U V Run Good Ty _)).
intros _ en z v aa ak Hit TimeZ Ben Kaddr Body We.
destruct Ben as(_&Ien&_& (RM&Cache&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
+pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
+exact(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor RM Cache Idx Order Kaddr Hi Fit Body h addr Above We).
Qed.
End Qcbo.
Module Qcbp.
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
Import QaA QgJ QbgV Qb6 QbHl QbHr QbHm QbHn QbN7 QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qap QbNM Qh2 QaU Qor QFY QjX QrR QcJz QdE QQ Qa6 QgH Qbb Qfb Qaw Q2A Qxn Qab QaC QdT Qao QJ Qac QcKR Qby QiI QaI Qm3 QaR QN Qaq Qas SiteTracker QEL Qaz Qbv QFs QaQ Qae Qay Qad.
Import QzJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Definition history_buffer_reservations {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=forall X,Y7 x bs tx msg fence first X ->Y7 y bs tx msg fence first X/\
forall b len a,X b len ->sel b len ->w2n(YE bs)+64<=w2n b ->YB b len a ->memory y a=memory x a.
Lemma history_buffer_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:Yl y=Yl x ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya4 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.
Lemma history_buffer_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:history_buffer_reservations x y bs tx msg fence first sel ->history_buffer_reservations y z bs tx msg fence first sel ->history_buffer_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.
Lemma history_buffer_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:Yb8 x y bs tx msg fence first ->
(forall a,w2n(YE bs)+64<=w2n a ->w2n a+8<=w2n Yz ->memory y a=memory x a) ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;lia.
Qed.
 
Lemma history_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->history_buffer_reservations c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:YfyP b hp(YE bs)).
{ right;refine(YeeK hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Yb8 c e bs tx msg fence first).
{ refine(YJp c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(history_buffer_reservations_trans c e _ bs tx msg fence first(fun _ _=>True) (history_buffer_reservations_low c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(history_buffer_reservations_trans e u2 _ bs tx msg fence first(fun _ _=>True)_(history_buffer_reservations_frame u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfyQ e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(YdY u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
Theorem history_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YhzR f=true ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yao x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(history_buffer_reservations_low x z _ _ _ _ _ _(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold YhzR in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywr guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans x c z bs tx msg fence first _(history_buffer_reservations_frame x c _ _ _ _ _ _ eq_refl)_).
pose proof(history_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order(YhM x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,Y7 x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->w2n(YE bs)+64<=w2n b ->YB b len addr ->memory z addr=memory x addr.
Theorem history_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->history_load_words x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(o,t) ->Yaf o ->qbb h ev rec t/\history_load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=history_load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(YhzW I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(history_buffer_reservations_frame h h _ _ _ _ _ _ eq_refl))Q Run Good).
- intros x z E D B[Prior|Result];[left|now right].
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yi0 x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Ytw x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YCh h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yi18 h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YB in Cell;lia. }
left;refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qcbp.
Module Qcbq.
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
Import QaA QbgV QZ4 QGo Qjp Qb6 QbHl QbHm QbTA QbEl QT Qko QLY Qb0 FirstDirectRows QaJ Qap Qaj Qwo QCC Qh2 QjX QdE QQ Qab Qai Q2M Qao QJ Qac Qah Qfm Qm4 Qcbp QcJo QcJr Qaa QN Qaq SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition history_load_reads(s:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec(sel:word 64->N->Prop):=let Pass:=fun x y=>history_buffer_reservations x y bs tx msg fence first sel in
forall g,reached YA s(Yi guestFn_op_sload)g ->Yl g=Yl s ->forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words x z bs tx msg fence first sel.
Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec(sel:word 64->N->Prop)bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yaz sys ev rec ->YH ev ->Ydc sys bs pl rows n bo arr tx log builder msg fence first ev a b ->Ykw sys bs pl rows n bo arr tx log builder msg fence first ->YfM sel sys ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_reads sys lower bs tx msg fence first ev rec sel.
Proof.
intros D start Site U P Cut St Fr L Owner Disjoint Sizes.
intros h At E x z site args bd ls rt v Lex Call En Run _ _ _.
intros X RX base len watch Own Pick High Cell.
destruct(Sizes base len Pick)as(SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(h0&old&fresh&warm&Ptr&_&Bound&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yol sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YBN sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yi guestFn_op_sload)h Yfz(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
destruct(Ymz input ctxt s0 k sys bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&item&Low&Work&_&_&_&Prefix&_).
pose proof(Disjoint ws item(proj1 Prefix)base len Pick)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
assert(PreH:YbG(Yl h)ws item kb bs pl rows n bo arr tx log builder msg fence first)by(rewrite E;exact(YcK sys(Yl sys)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)).
pose proof(Yfaq(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first PreH ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHl.YfiT h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
pose proof Order as(KeyLo&KeyHi).
refine(storage_read_word(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(unfold YB in Cell;lia)_ _ Run).
- intros u Ru Gu Du Bu Wu.
pose proof(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)as RT.
pose proof(YJp(set_locals ls(dec_clock x))u(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx'
(N.le_refl 88)ltac:(change(216<=w2n bs);lia)Order Gu Du Bu(fun p _ _ H=>Wu p H)X RT)as RTu.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yij u bs tx msg fence first base_regions X Ru RTu)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
assert(Ph:Yo h h0)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgIq h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfam x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfan(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep c l Hit).
Qed.
End Qcbq.
Module Qcbr.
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
Import Qb6 QT Qag Qko QuH QcKM Qfa Qes QaJ Qap QbK Qaj Qa7 Qwo QCC QjX QrR QdE QQ QbS Qab Qai Qc9 Qao QJ Qah Qfm Qm4 Qcbp Qcbq QcL3 QTG QUV Qaa QN SiteTracker QG Qaz Qbv Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->forall sel,YfM sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(Yi2u input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads s lower bs tx msg fence first ev rec sel).
{ refine(dispatch_history_reads input ctxt s0 k lower s ev rec sel bs pl rows n bo arr tx log builder msg fence first a b D Site U P _(proj1 X)Fr L Owner Clear Sizes).
rewrite Run;exact Time. }
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yi10 input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yi0z input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached YA s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
intros owns R ptr len addr Own Pick Above Cell.
destruct(Sizes ptr len Pick)as(_&Bound).
pose proof Cell as(_&End);change(w2n Yz)with scratchStart in Lim.
assert(Below:w2n addr+8<=scratchStart)by lia.
destruct(YUL s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YVP YA s s t ev rec 84 addr ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yol s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yg6 s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yi guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
assert(Post:qbb g ev rec y/\history_load_words g y bs tx msg fence first sel).
{ refine(history_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yi guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Enter)Run Body)). }
apply(YXw y ev rec addr _ Below(proj1(proj1(proj1 Post)))).
rewrite(proj2 Post owns(Ya4 s g _ _ _ _ _ E owns R)ptr len addr Own Pick Above Cell).
exact(f_equal(fun x=>memory x addr)E).
Qed.
Theorem history_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->forall sel,YfM sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n tx) ->history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&_&_&Thp&Fm&Size&_).
intros base len Pick;specialize(Sizes base len Pick);lia.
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
Import list.
Import pan_commonProps.
Import QlS QcI Qjp QfM Q2F Qfo QEP Qar QBg Qr8 Qn9 QaD Qb9 Qfm QZe Qpf Qid QyH QeN QaR Qaq Qas QhD Qm4.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YijF(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n bs<=w2n log ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Own Clean Ends Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>sel b len \/YnZ ws item b len).
assert(Clear:forall q,List.In q inner ->Yaw X q).
{ intros q I.
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ destruct(Ends b len W)as[Old|[From To]].
2:{ pose proof(proj2(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
unfold YV in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIN s hp q d size Rq Seg));lia. }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yla s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIN s hp q d size Rq Seg));lia. }
assert(Base:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split;[exact Own|].
exists item,address,inner.
exact(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj(Clean ws item Cache)(conj Base Clear))))).
Qed.
Theorem YijG(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n bs<=w2n log ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder Storage Own Clean Ends.
exact(YijF s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Own Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcbs.
Module Qcbt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmd QT Qax QcG Qfl QfE Q2M Qao QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import list.
Import QbTA QbEl Qjp QZ4 QcI QcJo QcJr QaJ Qai QG Qb8 Qas Qa6 Qbv Qaz QY QQ Qaj Qab Qaa SiteTracker QaI Qd6.
Import ListNotations.
Import QcJs QaA QhD QbgV Qb6 Qaq QcJm QaR QZ Qar.
Import lemmas.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n base ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->216<=w2n bs ->Y7 c bs tx msg fence first X ->X base len ->w2n(YE bs)+64<=w2n base ->YB base len watch ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yao c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order
ltac:(unfold YB in Cell;lia)_ _ Run).
- intros x Rx G Dm B W.
pose proof(YJp c x(n2w 88)bs pl rows n bo arr tx log builder msg fence first RM(N.le_refl 88)Floor Order G Dm B(fun p _ _ H=>W p H)X RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yij x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End Qcbt.
Module Qcbu.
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
Import Q2F Q9Q Qb6 QbEl Qty QEP Qar QT QU Qr8 QaJ QaD Qa6 Qai QJ Qb8 Q7i Qfm QcWK Qpf QcWJ QhD QvA QN Qaq Qas QG Qaz Qbv Qae QcWo Qcbt QcJt QcJr QeN Qjp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yi guestFn_get_storage_original \/
(body=Yfz/\w2n(YE bs)+64<=w2n log/\Yf9 c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Yjc c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj c t/\
forall base len watch,X base len ->w2n(YE bs)+64<=w2n base ->YB base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(YiXa body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT&item&address&inner& (Place&Cache) &_&_&Clear&_).
pose proof(Yla c ws bs item(proj1 Cache)Place)as(_&Bound).
assert(Low:w2n ws<=w2n base)by(destruct Order;lia).
assert(Sep:Yaw(Y86 base len)item).
{ intros u m d size(-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> &_&_&Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia)RT Own High Cell Run).
Qed.
End Qcbu.
Module Qcbv.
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
Import QaA QKS Qb6 QZl QT QU Qan Qaj QOL QQ QbS Qs4 Qn5 QWq Qab Qai QJ QiI QnS Qaa QNq QaI QaR QNe QN Qaq QG QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\YeW s bs key) \/
(Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_&Own&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros a(Lo&b&len&R&C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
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
Import Qhe QbZd Qb6 Qc7x QY QU Qr8 QaD QQ Qb9 QcJj QaR Qaq Qas Qawr QaQ Qbq QaW Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X ->
(forall q,List.In q items ->Yaw X q) ->forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(YhyF s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhaU en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya4 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ right;exact High. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgVs en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya4 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qcbw.
Module Qcbx.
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
Import QcI Qhe QhH Qc7v QbTk Qxl QKS Q2F Qb6 Qbbl QDN QbTJ Qar QT QU FirstDirectRows Qan Qr8 Qn9 QaJ Qaj QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qb8 QeI Qah QSr QcWm Qid QeN QnS Qaa QaI QaR QN Qaq Qas QG QaQ Qcu Qad.
Import QY QbUa Qcbv Qcbw QxJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YhM s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcN s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\YeW account bs target \/Ye6 account tx 8 20 target/\Ye6 account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)
(YdO s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca(YdO s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgaZ input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yca after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgJl input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya4 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[unfold YB in Cell;lia|exists base,len;auto]. }
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s),
<-Stable,<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret X
Me(YDf en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Pos Tail(Ya4 after en _ _ _ _ _ Frame X RaX)Away base len watch Own High Cell).
Qed.
End Qcbx.
Module Qcby.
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
Import Qjh QbYb Qhe QbZ8 Qb6 QbZN QiA Qar QY QT Qan QaJ Qap Qm5 QgB QQ Qs4 Qn5 Qai Qao QJ Qb8 QeI QcKj QcKY QhD QvA QcWw Qaa QaI QN SiteTracker QG Qad.
Import Q7i QcWZ Qcbx QaD Qaq Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time Bundle.
destruct(YSr h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YBA x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdO x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1R x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya4 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Ycb s bs tx msg fence first target)in Query.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgB.Yd6 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Yf5 s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys
D Sys(Yn _ _ _ _ _ _ Path Visit)U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size(or_introl R)).
Qed.
End Qcby.
Module Qcbz.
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
Import Qjp Qar QT Quw Qvl Qap Qh2 QaD QdE QQ Qa6 Qab Qao QJ QcJh QhD QvA QcWd QN SiteTracker Qaz Qbv.
Import Q7i QcWZ Qcbp Qaq Qas QaI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem history_warm_site(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:let builder:=BuilderKeyBuffer buf in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(YBA x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as Init.
destruct Init as(RT&_&_&_&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(history_warm_storage e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
ltac:(lia)Mx Fr Name(All site x Lex) (Yiv x e fl ev c d eq_refl Car)L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I ltac:(lia)Cell).
Qed.
End Qcbz.
Module Qcc0.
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
Import QbgV QbN4 Qxl Qbgh QbTq QbTt QbUE QbTu QbN0 QEP Qar QT Qcc Qap QaD QaU QAK QQ Qa6 Qao QJ QhD QvA QN SiteTracker Qaz Qbv Qad.
Import Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem history_store_flow(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:let I:=fun x=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory h watch in
w2n watch+8<=scratchStart ->w2n log<=w2n watch ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgKT h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op(Pre&Same).
split;[exact(YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre&Motion).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yla x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(Yur ev watch Fr Bad);change(w2n watch+8<=w2n Yz)in Below;lia.
- apply Early;right;lia.
- apply Block;right;lia. }
destruct Eff as[S|W].
+refine(YBA x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)).
*intros a EndA;apply S;intro Bad;pose proof(Yur ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(Ygni x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y7n x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After G D B Early Rows).
++exact(YDw x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After G D B Block Rows).
Qed.
End Qcc0.
Module Qcc1.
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
Import Qij Q0x Qxl QbMY QDN Qar QT Qag QU QaJ Qap QaD QaU QcK0 QQ Qbk QaE Qce QJ Qac Qah QhD QoF Qil Qm3 QN QGf Qat Q7i Qjp QcWZ.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YijH(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X watch:let builder:=BuilderKeyBuffer buf in
let I:=fun x=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory s watch in
w2n watch+8<=scratchStart ->eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->I y/\Ya5 y ev rec) ->evaluate(YA,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder I Below Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=YaZ s(n2w 85)).
pose proof(YiN YA s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya5 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH YA s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YzG YA s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Same) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\
(forall name,List.In name YiF ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YTB u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\
(forall name,List.In name YiF ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(YfxA bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(YcN y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|exact(Yh7 y z ev rec(f_equal(@Yy _)SF)Stack)])Call)as(Next& (Dm&Byte&Keys&Words) &_).
now rewrite(Words watch Below).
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
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcVP QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv Qqu QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem history_store_dispatch_region input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->Yw2 lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n YG<=w2n bs ->Yao t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->w2n log+YJ<=w2n base ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends Sponge Regions base len watch Own High CellW.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhzn input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YijF s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
assert(Below:w2n watch+8<=scratchStart)by(pose proof(Ends base len Own);unfold YB in CellW;lia).
assert(Above:w2n log<=w2n watch)by(unfold YB in CellW;lia).
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
refine(YijH s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel watch Below
Fetch Ms Fr Gap(YcE s ev rec St)Before After Name _ Run).
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Start:store_scratch s ev rec l z).
{ refine(YiUu s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yy _)E)Cell). }
assert(Writers:forall site args x body ls rt v y,lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->Yao y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiXh h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiXi y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ Regions).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcE s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\memory z watch=memory h watch).
{ split;[exact(proj1 Post)|exact(eq_trans(proj2 Post)(f_equal(fun x=>memory x watch)E))]. }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws sel lower r watch Below Above
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yac _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Prior)En RunY EndY.
set(BundleY:=Yjc y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
assert(Still:BundleY/\ (forall origin,Yrj origin x ->Yrj origin y) ->memory y watch=memory x watch ->BundleY/\memory y watch=memory h watch).
{ intros(R&_)Eq;exact(conj R(eq_trans Eq Prior)). }
assert(ReadStep:BundleY/\Yrj x y/\
(forall ptr width a,sel ptr width ->w2n(YE bs)+64<=w2n ptr ->YB ptr width a ->memory y a=memory x a) ->BundleY/\memory y watch=memory h watch).
{ intros(R&_&Keep);exact(conj R(eq_trans(Keep base len watch Own ltac:(lia)CellW)Prior)). }
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still(YiXM h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY)_).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY base len watch Own High CellW).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi28 h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read(Yi guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2l s bs pl rows n bo arr tx log builder msg fence first Gd/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:Yf9 h tx).
{ apply(proj2(Ygw s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6s h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcN s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YDf s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YA6 h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdO s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya4 h h bs tx msg fence first eq_refl)|].
destruct(YfP bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:Yl3 bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcE s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yom s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2n input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi2H h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
refine(Still(YiXm input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre)_).
exact(history_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own High CellW). }
destruct(YiXP input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read Yfz input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|reflexivity].
refine(YBA s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem history_store_dispatch input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->Yw2 lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n YG<=w2n bs ->Yao t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->w2n log+YJ<=w2n base ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D
Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcc2.
Module Qcc3.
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
Import Qhr QdY QU Qdz QdW QwM QhU FrameIterationWork QQ QJ QfO QcZp Qlz Qid Qpq QN Qaq Qas Qae Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:mapped a ->Yax a ->YbO bs tx log bo arr floor ->YfG bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->
(forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->Ye4 dir(w2n arr+128) (w2n tx)sel a ->exists hp parts records zones index,Yo a hp/\w2n hp<=w2n Yz/\
YqI a dir(w2n tx)parts records zones index/\
(forall base len,(sel base len/\w2n arr+128<=w2n base/\w2n base+len<=w2n tx) ->forall p,YB base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yevr a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yo in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YOc _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YieL a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi base len ltac:(lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End Qcc3.
Module Qcc4.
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
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->w2n op<>85 ->Keep a b).
Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yh ->Yj5 head lower L ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,YdE L head a(lower+1) ->YfM sel a) ->history_after_account head lower ->history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdE L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames(path_mapped _ _ _ _(conj CodeStart(Qaj.YR _ _ _ D)) (Yn _ _ _ _ _ _ Root At))
(proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85/\forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yw2(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(YiiD start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yd9 a).
{ intro Code;exact(proj1(YGv start a pre CodeStart(Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfP bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge(Yej b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)c len addr Own ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yy9 input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YR _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes
owns R c len addr(Incl c len Own)Own ltac:(lia)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qcc4.
Module Qcc5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QU QcGE Qb3n QbF Qan Qaj QQ Qab Qai QdB Qaf QJ QwJ Q1W QcN QcGF Qaa QN Qaq QG Qb3P QdX Qgc Qgn Qbo Qae Qad.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Section ReadLinks.
Variable deploy:prog 64.
Theorem YijI(Choice:YU4 deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Y7a deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Bounds a W)as L.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGF.pre_getter_checked])Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcc5.
Module Qcc6.
Import QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QU Qdz QbF Qjn Qan Qaj QQ QcH Qab Qai QbLG QdB QJ QaV QXE QYv QcbZ QCY Q2T QcGN QcN QiL QcGC Qic QcGF Qaa QHM QG Qae QaW QdX Qcu Qad QDD Q4G Q4B Qaz Qob.
Open Scope N_scope.
Import alignment.
Import QZ QY.
Import QcZT QcZU QcZS Qcc5 Qaq QN.
Local Opaque evaluate Yh guestAst.
Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Ybt entry log ->YVi root ->Ygl start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YB region size watch ->w2n arr+128<=w2n region ->YXV root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(YlU root entry _ x log(proj1 M)Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo7 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YlU root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygl start(Yi guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(YiVF _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(YijI _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcc6.
Module Qcc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbP QT Qa2 QU Qql Qap QaZ Qcd QQ Q6C Qaf QJ Qyk Qac Qbm QN QHM Qae Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Theorem YijJ {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yi guestFn_set_code)s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(Ydv q rest c last ret(Ymq q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc5 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPF(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbI k _(@Ybx F k 6)deposit_hash_statement(All k K)c u None(YP _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfsw c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
End Qcc7.
Module Qcc8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import lemmas.
Import extra.
Import QY QT QbLD Q5u Qa2 QU QZ Qap QcA Qpj QQ Qab QbLF QbJ Qaf QJ Qyk Qac Qbm Qaa QN QbLE QHM Qae Qbo Qait Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YijK {F}(s t:state 64 F)hp hash ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "h")hash ->evaluate(YYP,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YYP s(Yi guestFn_modify_state_commit)en/\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YYP in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest s _ _(Ymq q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child YYP s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Ydd2 s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest u _ _(Ymq q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybe u _ _ _ Au)).
destruct(ProofBatch0088.QbLD.Yfso u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yz);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest v _ _(Ymq q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Yc5 v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yi guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Ypj _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(YlD(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd4w s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbI key _(Ybx key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import extra.
Import Parameters.
 
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiJ.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yi guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YijL t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y49 YH3 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfsp).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydv g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiJ s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yqs _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YH3 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y49 YH3 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfss s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YQ _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k L;apply G;cbn in L;intuition congruence)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(YlD(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YijK c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YQ _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End Qcc8.
Module Qcc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf QbEg Qar QT QU Qdz QbF Qjn QQ Qab QdB QJ QaV QcZW Qcc8 QCY Q2T QcGN QcN QiL QiI Qaa QaR QN QHM Qae QaW Qcu Qad.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yh guestAst.
Lemma YijM {F}(x y:state 64 F)w:Yidd x y ->Y1w x w ->Y1w y w.
Proof.
intros Keys(fp&sp&Fp&Sp&Rest);exists fp,sp;split;[rewrite Keys;[exact Fp|cbn;tauto]|].
split;[rewrite Keys;[exact Sp|cbn;tauto]|exact Rest].
Qed.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YijN(watch:word 64):=forall call site fin hp ptr len value,reached root entry(Yi guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb6 20 owns key) ->reached(Yi guestFn_set_code)call YiJ site ->Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->evaluate(YiJ,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yah owns hp top) ->Yax site ->Y1w site watch ->Yidd site fin/\memory fin watch=memory site watch.
End Hash.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yax s).
Lemma YijO:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbO bs tx log bo arr floor ->Ybt entry log ->YVi root ->w2n msg+176<=w2n packet ->scratchStart<=w2n watch ->Yidf root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YijN root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room High Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links Order.
set(wide:=Yah owns hash top).
set(reg:=fun st:state 64 F=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yax x) /\Yidd site x/\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb6 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(YijL site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links) (conj(fun _ _=>eq_refl)eq_refl)))).
- intros x y My E((R&W) &K0&Prev);split;[|split;[intros k I;rewrite(f_equal globals E:globals y=globals x);exact(K0 k I)|now rewrite(f_equal memory E:memory y=memory x)]];split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys Hi((R&W) &K0&Prev);split.
2:{ split;[intros k I;rewrite Keys;[exact(K0 k I)|right;right;exact I]|now rewrite Hi]. }
split.
+refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtM x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &K0&Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb6 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YYp hash top hash 32 Al(Ylx _ _) (N.le_refl _)Fit a W). }
pose proof(YlU root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidZ x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y5a tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y5a;cbn[List.In];tauto)ltac:(unfold Y5a;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
split.
+intros k I;rewrite(Yide _ x out v(or_intror eq_refl) (proj1(path_mapped _ _ _ _ M To))Run k I);exact(K0 k I).
+pose proof(Yqh x bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdY x bs tx msg fence first wide _(fun b n B=>or_introl(Base b n B)) (proj1 R)))as Layout.
destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(YfaP root entry x out bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first
Y5a tab hash v desc M Layout Lo ltac:(lia) (proj1 Names)(proj2 Names)ltac:(unfold tx_rows,Y5a;cbn[List.In];tauto)Slot Tab Key Val To Run watch High)Word0).
- intros body x out v Kind Visit K(R&K0&Word0)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia) (YijM site x watch K0 Order))as(New&Keys&Keep).
exact(conj New(conj(fun k I=>eq_trans(Keys k I)(K0 k I))(eq_trans Keep Word0))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End Qcc9.
Module QccA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbF Qjn Qan QQ Qab QdB QJ QaV Q19 QcZW Qcc7 Qcc9 Qwh QcN QcGG Qaa QG Qcu Qad.
Open Scope N_scope.
Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Theorem YijP start(watch:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->scratchStart<=w2n watch ->YijN root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->forall call fin ptr len value,reached root entry(Yi guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb6 20 owns key) ->Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,call)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg call owns/\Yax call ->Y1w call watch ->Yidd call fin/\memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links)Order.
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YijJ call fin hp len _ _ _ value Mc Ptr Max Len(Yft1 start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpy call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Ylx _ _)ltac:(lia)Room Bfloor Floor Ifloor _ Dom Byte(fun a A B=>Mem a A(or_introl B)));intros k K;apply Keys;cbn[List.In]in K|- *;tauto. }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yax site).
{ refine(YMZ call site bs tx msg fence first hp top owns hp 0(w2n YG)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound(or_introl High)). }
assert(Ks:Yidd call site)by(intros k I;apply Keys;right;right;right;right;exact I).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group L(YijM _ _ _ Ks Order))as(Kf&Keep).
split.
- intros k I;rewrite(f_equal globals Last:globals fin=globals last);exact(eq_trans(Kf k I)(Ks k I)).
- rewrite(f_equal memory Last:memory fin=memory last),Keep.
destruct Room as(R1&R2);change(w2n Yz<=w2n watch)in Low.
apply Mem;[|right;lia].
assert(w2n YG<=w2n Yz)by(apply N.leb_le;vm_compute;reflexivity);lia.
Qed.
End Hash.
End QccA.
Module QccB.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q2P Qdz Qav QbF Qan Qaj QQ Qai QdB QJ QMv Qcba QcbZ QwJ QN QG Qaz QdX QWA Qcc6 QcZS QcZR QcZQ QcN QaR Qaq QU Qb6 QiI QT Qcu Qae Qad Qab.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import panProps.
Import QccA Qcc9 QcZW.
Local Opaque evaluate Yh guestAst.
Theorem YXW input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Ybt en log ->YVi root ->Ygl start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yi guestFn_set_code)x ->YYl bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yax x ->forall watch,scratchStart<=w2n watch ->Y1w x watch ->Yidd x y/\memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut(Rx&Catalog)Prev watch High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(YqH x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb6 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
refine(YijP root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start watch M(Qav.Yae _ _ _ D)Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)High _
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)Order).
refine(YijO root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
Me Broad Geo Names Stable Room High _).
exact(Yidg input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Geo Names Stable Origin Root Room watch High).
Qed.
End QccB.
Module QccC.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q2P Qdz Qav QbF Qan Qaj QQ Qai QdB QJ QMv Qcba QcbZ QwJ QN QG Qaz QdX QWA Qcc6 QcZS QcZR QcZQ QcN QaR Qaq QU Qb6 QiI QT Qcu Qae Qad Qab.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Ybt en log ->YVi root ->Ygl start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yi guestFn_set_code)x ->YYl bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yax x ->Yb8 x y bs tx msg fence first/\
forall more,Y7 x bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YB b l watch ->memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);pose proof(YqH x bs tx msg fence first protected more Rx Tgt)as Tables;assert(Sub:forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size O;left;exact(Protect b size O)).
- pose proof(YHI input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Sub KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Post&_) &_).
exact(YdY y bs tx msg fence first wide more(fun _ _ O=>or_intror O)Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
M(Qav.Yae _ _ _ D)Root ltac:(lia)ltac:(lia)ltac:(lia)ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell)))Sub _
x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch
Me(fun q size H=>Next q size(Sub q size H))Geo Names Stable Room b l(Next _ _(or_intror O))Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded
D U P Nib Sponge Bl Arr Floor(fun q size H=>Next q size(Sub q size H))KeyEnd Geo Names Stable Origin Root Room
b l watch(Next _ _(or_intror O))Cell Low).
Qed.
End QccC.
Module QccD.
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
Import QlS QcI Qjp QfM Q2F Qfo QEP Qar QBg Qr8 Qn9 QaD Qb9 Qfm QZe Qpf Qid QyH QeN QaR Qaq Qas QhD Qm4 Q2P.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YijQ(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len/\w2n msg+176<=w2n b) ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (b=msg/\len=176))) ->Ycr s bs tx msg fence first frames ->w2n bs<=w2n log ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/Yn0 s frames b len).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
(owns&Own&Full)RT Clean Ends Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(sel b len \/Yn0 s frames b len) \/YnZ ws item b len).
assert(Clear:forall q,List.In q inner ->Yaw X q).
{ intros q I.
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[[Selected|W]|Curr].
{ destruct(Ends b len Selected)as[Old|[-> ->]].
2:{ pose proof(proj2(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
pose proof Lay as(_&_&_&_&_&Fm&Size&_).
unfold YV in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIN s hp q d size Rq Seg));lia. }
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yla s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIN s hp q d size Rq Seg));lia. }
assert(Base:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(YqH s bs tx msg fence first sel(Yn0 s frames)RT _).
refine(Yej s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len[Selected|(p&r&I&Rel)]c k Seg.
{ exact(Clean ws item Cache b len Selected c k Seg). }
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.
Theorem YijR(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len/\w2n msg+176<=w2n b) ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->Ycr s bs tx msg fence first frames ->w2n bs<=w2n log ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/Yn0 s frames b len).
Proof.
intros builder Head Own RT Clean Ends.
exact(YijQ s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel
Head Own RT Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End QccD.
Module QccE.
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
Import QDc QOZ QT Qag QU QRo Qe5 Qcc QaJ QbD Qap QaF QaU QQ Qbk Qab QaE Qce Qao QJ QaV Qac QoF Qil QN QGf QbEw SiteTracker Qat.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Section History.
Context {F:Type}(s:state 64 F)(watch:word 64)(P:state 64 F->Prop).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Below:w2n watch+8<=scratchStart.
Hypothesis Transfer:forall x y,Yln x y ->P x ->P y.
Let Step:=fun x=>P x/\memory x watch=memory s watch.
Lemma watch_move x y:Yln x y ->Step x ->Step y.
Proof.
intros A(I&W);split;[exact(Transfer x y A I)|].
exact(eq_trans(proj2(proj2(proj2 A))watch Below)W).
Qed.
Lemma YijS(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply watch_move;apply(YfgK x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition YijT main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.
Theorem YijU main(start t:state 64 F)lower ev rec:mapped start ->Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Step s ->YijT main start lower ->evaluate(YA,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yaf r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRZ h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _;exact(watch_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(YijS s h Eq Seed). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfb7)by(right;now left).
set(Q:=fun y:state 64 F=>Step y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=YaZ s(n2w op)).
pose proof(YiN main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(YijS x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl s ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(proj2 Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
rewrite(f_equal(@memory 64 _)Fin:memory t=memory last).
exact(eq_trans(Words watch ltac:(lia))(proj2 Qz)).
Qed.
End History.
End QccE.
Module ReceiptHistoryRelocationStep.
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
Import QEG Qsq Qxn Qac Qah QaR Qaq Qbo QbXV QaD Qaz.
Open Scope N_scope.
 
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns/\
forall b len,owns b len ->(w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b) ->forall p,YB b len p ->memory y p=memory x p.
Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YSB x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yl y=Yl x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:=covered_step s t tx msg/\history_relocation_step log s t bs tx msg fence first.
Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YMv s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.
Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YGa s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End ReceiptHistoryRelocationStep.
Module QccF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgJ Qbe QbXV QbXX Qty QY QT QbLe QbLh Qb09 QU Qax QdI Qair QQ Qa6 Qdu Qfb Qab QdT QHS Qaf Qao QacO QJ QbLf QeI Qah Qb9 QaI QTW QN Qaq Qas Qaz Qbv QaQ QuY Qae Qa3 Qea Qam QlH QaW QCI Qcp QCu Qb6 QiI QbHO QSw QgH.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->Yf9 s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.
Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->covered_step en caller tx msg/\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YGa en s t tx msg Cov(YMv s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel(history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YMv en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\YbZ s bs tx/\Yb1 s tx/\
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzR s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhK s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBi s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(Yfud en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yx row) ->Ybd z hp row ->YaP z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yo z hp ->Yj z tx 24=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->YaP z hp row/\
YJX(Yx row)(array_order(table_arrays_at row))
(YcX(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row(Yx row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yo in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdcW z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YGa en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5f z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I)W). }
exact(YgRL z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret
Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuV z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YGa en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X Tables RX)as Group.
pose proof(YfgT z t bs tx msg fence first O Group(or_introl Buffer)
(proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I(_&Bound)p0 W;apply Words;right;pose proof(proj2 Order);unfold YB in W;lia. }
apply(Y5e z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgRP z t bs pl rows n bo arr tx log builder msg fence first hp(YE bs)64
Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End QccF.
Module Q3a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QCu Qb6 QY QT QFQ QU Qsq QaD QgU QQ QgH QQ2 QSw Qab Qbs QJ QeI Qb9 QiI Qb2y Qi5 Q0V QaI QJ1 QTW Qaq Qas QaQ Qae Qea QlH QaW Qcp Qad.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YJ).
{ left;unfold base;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
split.
- apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YVB s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I(L&_)p W.
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Yc3 s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YB in W;apply Write;lia.
Qed.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+destruct(Yf5f z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+destruct(Yf5e false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End Q3a.
Module QccG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QZk QCu Qb6 QY QT QSL QaD QgU QQ QgH QQ2 Qab Qbs QJ QeI Qb9 QiI Qb89 Qb00 QaI QTW Qas QaQ Qae Qea QlH QaW Qcp.
Import ReceiptHistoryRelocationStep Q3a.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem history_relocation_jdel {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yecx clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yxo s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X Tables RX)as Group.
destruct(Yf2G z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row(Yx row)value O(fun b len I=>or_introl I)Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yj z tx 32=Word(Yx r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya8 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End QccG.
Module ReceiptHistoryCoveredDestroy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbXY QbYd QbXV QY QT QbLh QaD QQ Qa6 QHS QeI Qac Qah QaI Qaz QbLm Qbv QaQ Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep QccF QccG.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Theorem history_covered_destroy_storage {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfur en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(YTK en caller(YIr)(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym9 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _(history_transfer_trans log caller z t bs tx msg fence first _(history_transfer_trans log z last t bs tx msg fence first _(history_transfer_data log last t bs tx msg fence first(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(history_clear_prefix_effects en caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(history_transfer_data log caller z bs tx msg fence first(f_equal(@Yy F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgUS en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End ReceiptHistoryCoveredDestroy.
Module QccH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3a.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem history_covered_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(YgUa en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QccH.
Module ReceiptHistoryCoveredTransfer.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbYi QbXV QbYX QT QFt QCZ QU QaD QQ Qa6 Qab QJ QeI QaI QdC Qaz Qbv Qea QlH QaW QCI QbLq QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep QccH.
Open Scope N_scope.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Import Parameters.
Theorem history_covered_account_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx8 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End ReceiptHistoryCoveredTransfer.
Module QccI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QbXY QbXV Qhe QbXX QZk QCu Qb6 QKp QXe QY QT QFQ QFt QU QNo QaD QQ QgH QQ2 Qab Qbs QJ QeI Qah Qb9 QiI Qi5 Q0V QaI QTW Qas QnQ QaQ Qae Qea QlH QaW Qcp.
Import ReceiptHistoryRelocationStep Q3a.
Open Scope N_scope.
Import panProps.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem history_created_transfer_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx8 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb8 s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgVr z bs tx msg fence first ca account_row stop row(Yca s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeZC z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YoX z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YGa s z t tx msg _(YGa z last t tx msg _(YMv last t tx msg(f_equal(@Yy F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y5e s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRP s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y5e z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgRQ z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QccI.
Module QccJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYj Qhe QbhQ Qbed Qbec QbYX QKp QT QCZ QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QN QdC Qaz Qbv QaQ Qea QlH QaW QCI QbLq.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QccI.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem history_created_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->Ycb en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yca en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(Ygi4 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Import Parameters.
Theorem history_readable_transfer_commit {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YoB tx sender \/Ycb z bs tx msg fence first sender) ->
(YoB tx recipient \/Ycb z bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\history_transfer_step log z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym9 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(YoB tx key \/Ycb z bs tx msg fence first key)).
{ destruct(YNd en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgUE z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(Ygi5 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End QccJ.
Module QccK.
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
Import Qjh QaA QHV QeI QbYb Qb6 QZl QT QU Qan QgB QbS Qxn Qai QJ Qgl QcOi QnS Qaa Qbh QaI QaR QN QG Qbo QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->
(Yao s bs pl rows n bo arr tx log builder msg fence first/\YbZ s bs tx) ->forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbYb.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM(proj2 Ix)Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t).
{ refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\frozen O bs s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya4 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Ytw u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End QccK.
Module QccL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qhe QXT Qbf3 Qbf4 QCu Qb6 Qblo QbmS QT QCZ QU QcR Qsq Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb QbM0 Qab Qai QdT Qaf QJ Qb8 Qaa QN Qaq QdC QG Qaz Qbv Qbo Qam QbLq Q1Y QccJ QccK QcOi QxJ QaR.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Theorem history_transfer_word_region(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->R fin/\Yb8 en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Yb8 en x bs tx msg fence first/\memory x watch=memory en watch).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yfvf en fin P value M(conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgRS x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Fields&Links) &Own&Word)Frame Upper _ _;split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+split;[intros X V;exact(proj1(Yxy x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&Top&Limit&_).
pose proof(Yc3 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At(Tables&Own&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb8 z y bs tx msg fence first/\
forall a,YB msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(YZd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(YeO en z y _ _ _ _ _ Oz Keep)|]].
assert(Q:YiDt z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(Ylf z bs tx msg fence first key Cr(proj1(proj2 Tz)))]. }
refine(eq_trans(transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge key Q Addr(conj(proj1 Tz)(proj1(proj2 Tz)))held(Oz held Input)watch _)Word).
split;[unfold YB in Cell;lia|exists base,len;auto].
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->YoB tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&_&Keep).
split;[exact New|split].
+intros X V;exact(proj1(Keep X(Own X V))).
+exact(eq_trans(proj2(Keep held(Own held Input))base len Region(conj LogEnd KeyEnd)watch Cell)Word).
Qed.
Theorem history_transfer_word(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->w2n watch+8<=w2n tx ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->R fin/\Yb8 en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Input Region Cell LogEnd KeyEnd(or_introl WatchEnd)).
Qed.
End QccL.
Module QccM.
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
Import QEy Qjt QD4 QCd QOM QOi Qee Qb6 QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qts QJ Qb8 Qac Qao Qah Qo6 QMk QN7 Qaa QN QdC SiteTracker QG Qaz Qbv.
Import QJj QccL QhD QcI Qaq QaR Qas Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem move_placed_word(X:word 64->N->Prop)base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->Yba start ws ->YtZ log items item ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Y7 en bs tx msg fence first X ->X base len ->YB base len watch ->w2n log+YJ<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->Step t/\Y7 t bs tx msg fence first X/\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low EndWatch.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Pro RX Reg Cell Low ltac:(lia)EndWatch Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as(_&Own&Word).
split;[|exact(conj(Own X RX)Word)].
exact(YiYO input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YLg _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem history_destruction_transfer_region input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->X base len ->YB base len watch ->w2n log+YJ<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(Gap:YtZ log inner item).
{ intros b0 size0 c size[(-> & ->)|(q&I&Seg)]Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0(or_intror(or_intror Piece))Seg)as Away.
unfold YV in*;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address(w2n tx)kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(YLP bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After x y eq_refl(conj Rs Pl))
(Ya4 x y _ _ _ _ _ eq_refl X Rt)Reg Cell Low EndWatch)as((Rnew&Pnew) &Rz&Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.
Theorem YijV input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->X base len ->YB base len watch ->w2n log+YJ<=w2n base ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch.
exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Reg Cell Low(or_introl EndWatch)).
Qed.
End QccM.
Module QccN.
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
Import Qjt QbXn QbVP QbVJ Qar QY QT QU Qcx QZ QaD QQ QbO Qab Qao QJ Qo6 Ql9 QN Qas SiteTracker Qad.
Import QcX9 Qcbh QhD QbW3 QaR QaA Q2P QiI QSw Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YijW(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\forall base len watch,X base len ->YB base len watch ->memory z watch=memory x watch.
Proof.
intros M B At Here En Run Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc&High&Rs&Sep).
destruct(YiYA o bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run(conj Rs Pl))as((Rnew&Pnew) &_).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
set(O:=fun b len=>X b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 y bs tx msg fence first O).
{ exact(YqH y bs tx msg fence first X _(Yhg x y bs tx msg fence first X eq_refl Rt)RM). }
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
- split.
+refine(YdY z bs tx msg fence first O X(fun _ _ H=>or_introl H)_).
exact(YgNm y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc(conj High(conj Rnew Sep))))).
- intros base len watch Held Cell.
exact(YijC y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO base len watch(or_introl Held)Cell).
Qed.
End Warm.
End QccN.
Module QccO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt QbXn QbTk QiA Qar QT QU Qan QaJ QZ Qaj QaD QgB QQ QbS QbO Qab Qai Qao QJ Qb8 Qo6 QSr Qaa QN SiteTracker QG Qad.
Import QcX7 Qcbv QhD QvA QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem history_alive_bundle input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\frozen X bs en z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y/\frozen X bs en y).
{ pose proof(YBA en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Live)as Initial.
destruct Initial as(Rt&item&address&inner& (Place&Cache) &Gaps&Loc0&High&Rows&Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rt)as(Next&Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(YiTm input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place).
- exact(YgJl input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(YBA y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem history_destruction_alive input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End QccO.
Module QccP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt Qhe QbhM QHV Qee Qb6 QiA Qar QT QU Qan QaJ Qaj QaD QgB QQ Qa6 Qs4 Qn5 Qab Qai Qao QJ Qb8 Qac Qo6 QWO QnS Qaa QN SiteTracker QG.
Import QcX8 Q98 QcOi QcPT QhD QSw QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem history_destruction_getter input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
destruct(YiY9 input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first(w2n tx)ws item inner
D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound(conj Rs Pl))as((Rnew&Pnew) &_).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
assert(Query:YiDt y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(Ylf y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
pose proof(Yhg x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+exact(proj1(YiFs X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry)).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry).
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
Import QbXV QbYS Qbk3 QDc Qb6 Qd0 Qcs QY QT Qa2 QDA Qcc Qn9 Qap QfQ QaF QaD QAK QQ Qiw Qab Qbl Qao QJ Qo6 QcX5 QeN Qkk QN Qaq Qas Qip SiteTracker QcY QhO Qae Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Import QaR.
Lemma YijX {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret(X:word 64->N->Prop) (watch:word 64):Y7 x bs tx msg fence first X ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->memory t watch=memory x watch.
Proof.
intros RT Low M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct RT as(ptr&old&fresh&warm&Now&_&_&_&TF&FM&MF&FH&_).
refine(Ygtx s y t ev tx msg hp watch tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
End QccQ.
Module QccR.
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
Import Qjt QbYP QDc QbYO QbkR QbXf QbhV QbhX Qee Qb6 QHf Qbhd QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QcLA QaD QQ Qa6 QbO Qab Qai QJ QcX6 QMk Qaa Qm3 QN Qaq QdC Qas SiteTracker QG.
Import QccQ QhD Qbhe Qo6 Qac Qao QaR Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YijY input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rx&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yaw(YcJ s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcJ s ev p len ->forall c sz,YZ item c sz ->YV p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rtmp.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rtmp.
exact(proj1(Ygun input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3E input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y0g input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
split.
- split.
+exact(proj1(Ygpx s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call)Prev X R0).
+destruct(YiY6 s h x z pl rows n bo arr log buf address(w2n tx)kb ws item inner ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev(conj Rs Pl)Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov
Dom Cells Hx At Here En Call)as((Rnew&Pnew) &_).
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(YijX s h x z ev rec tail bs tx msg fence first hp site args body ls rt v X watch Rx Low
Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call).
Qed.
Theorem YijZ input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low.
exact(YijY input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl(or_introl Low)).
Qed.
End QccR.
Module QccS.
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
Import Qjt QDc QbYO QbkR QbXf QbhV Qee Qb6 QHf QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai QJ Qo6 QMk QcXB Qaa QN Qaq QdC Qas SiteTracker QG.
Import QcXC QhD QbWZ QbkS Qbhd Qac Qao QaR Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yija input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yaw(YcJ s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcJ s ev p len ->forall c sz,YZ item c sz ->YV p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
destruct(YiYF input ctxt initial k address(w2n tx)kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here(conj Rs Pl)En Call Bound)as((Rnew&Pnew) &_).
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Yb8 s y bs tx msg fence first).
{ intros owns RT;exact(Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns RT))). }
split.
- split.
+exact(Ygpu input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Visit Fr Ex Packet Res Header Pre Call X R0).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- destruct Rt as(hp&os&fs&ws0&Ptr&_&Max&_&Tx&Fm&Mf&Fh&_).
refine(YZl input ctxt initial k y z ev hp v watch D M0 Visit Fr Ex Ptr Max ltac:(lia)_ Call).
refine(Yguo s y ev rec l watch Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap;left;destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.
Theorem Yijb input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low.
exact(Yija input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl(or_introl Low)).
Qed.
End QccS.
Module QccT.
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
Import Qjt QDc QbYO QbkR QbXf QbhV Qee Qb6 QHf QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai QJ Qo6 QMk QcXB Qaa QN Qaq QdC Qas SiteTracker QG.
Import QcXC QhD QbWZ QbkS Qbhd Qac Qao QaR Qae QccE QccM QccN QccO QccP QccR QccS Qb8 QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws(X:word 64->N->Prop)base len(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->X base len ->YB base len watch ->w2n log+YJ<=w2n base ->YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YijT s watch(fun q=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X)main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here(Old&Word)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:QxJ.tracked X bs watch)by(split;[unfold YB in Cell;lia|exists base,len;auto]).
change(Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory s watch).
rewrite<-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(YijW s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Yija input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(YijY input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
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
Import Qjt Qee QHf Qar Qb5 Qko Qfa Qes QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qm4 QccD QccT QccE QlX QHx Qid QyH QhD QvA QeN QaR QN Qaq QdC QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_destruct_head(sel:word 64->N->Prop)base len watch input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Ysk s msg ->Yr3 s bs tx msg fence first ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->
(forall p size,sel p size ->(w2n p+size<=w2n tx \/ (p=msg/\size=176))) ->sel base len ->YB base len watch ->w2n log+YJ<=w2n base ->memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybv s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yn0 s frames p size).
set(Inv:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijQ s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head _ RT Clean Ends C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I d sz Item;exact(conj(Full ev rec tail Chain p r I d sz Item)(Stack ev rec tail Chain p r I d sz Item)). }
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(EndWatch:(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176))by(unfold YB in Cell;destruct(Ends _ _ Reg)as[PrevBand|[-> ->]];lia).
assert(Below:w2n watch+8<=scratchStart).
{ destruct Tables as(hh&_&_&_&_&_&Max&_&TF&FM&MF&FH&_).
change(w2n hh<=scratchStart)in Max;lia. }
refine(YijU s watch Inv Below(fun x y=>YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb O Before After)YA s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcE s ev rec(proj1 X))Cut(conj Seed eq_refl)_ Run).
refine(history_destruction_cases input ctxt s0 k kb ws O base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work(or_introl Reg)Cell LowBase Log(proj1 Seed)_ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End QccU.
Module QccV.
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
Import QeZ QfL Qdb QdW Qb0 QaJ Qba Qap QaF QoG QjB Qa1 QaK Qcr QJ Qah Qcc4 QfO Qxr Qlz Qms Qiu QeX QcN QN Qaq Qas QG Qa8 Qae Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->List.In(w2n op)Yn2 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->0<Ybj a ev 16) ->
(forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yu3 a ev rec) ->Keep a b.
Lemma history_last_writers start head lower:reached QG.entry_call start driver head ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YbS start x) ->history_launch_words head lower ->history_destruct_words head lower ->history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(YiiD start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold Yfr in Writer;unfold Ym5 in NotLog;unfold Yn2.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End QccV.
Module QccW.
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
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Theorem history_destruct_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE L head a(lower+1) ->YfM sel a) ->history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfP bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa H BufA Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)Storage(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>or_introl(proj2(Sizes p len0 Q)))Own WordIn ltac:(lia)).
Qed.
End History.
End QccW.
Module QccX.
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
Import QbrE Qbve QY QT QU Qe5 Qfa Qes QaJ QZ QbD Qap QfQ QbV QaF Qf1 QQ Qbk Qs5 QwS QaE Q5S QJ Qac QcR0 QlX Qa9Q Qkk Qil QN QGf Qat Qgx Qae Qad Qa5 QoF QbS.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem Yijc op(a out:S)ev rec lower watch:List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n watch+8<=scratchStart ->evaluate(YA,a)=(None,out) ->lower<=clock out ->
(forall x y r,reached YA a(Yi(YaA op))x ->Yl x=Yl a ->evaluate(Yi(YaA op),x)=(Some(panSem.Return r),y) ->lower<=clock y ->memory y watch=memory a watch) ->
(forall x y exn,reached YA a(Yi(YaA op))x ->Yl x=Yl a ->evaluate(Yi(YaA op),x)=(Some(Exception(strlit "EvmErr")exn),y) ->lower<=clock y ->YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh y/\memory y watch=memory a watch) ->memory out watch=memory a watch.
Proof.
intros Kind Fetch M Fe Gap Low Below Call Cut Success Failed.
set(en:=YaZ a(n2w op)).
pose proof(YiN YA a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YzH YA a en z op _ _ rv(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(memory(Yl z)watch=memory a watch).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(YzG YA a en z op _ _ exn(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YF(Yl z)ev/\
FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\
Ybh(Yl z) /\memory(Yl z)watch=memory a watch).
{ rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez&Cz&Bz&Keep).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(_&Words).
rewrite(f_equal(@memory 64 _)End:memory out=memory u).
exact(eq_trans(Words watch ltac:(lia))Keep).
Qed.
End QccX.
Module QccY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QbXu Qo3 QY QT Qkh Qd2 Qh7 QZ Qap QbU QbK Qye QaU Qgv Qbn QQ QjI Qi2 Qab Qao QJ Qbu Qac Qah QcR3 Qk7 QN QG Qd3 Qam Qau QcR7 QKS Qc1G Qc1J QbbE QNO QSP QbmH Qa5 Qb0 Qcbi QbY0 QTS Qae QU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma launch_expand_low q(start x t:S)ev rec site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->w2n q+8<=scratchStart ->memory t q=memory x q.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
exact(Low q).
Qed.
Lemma setup_history_watch(start s h pre:S)f0 ev rec r bs tx msg fence first q:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->w2n q+8<=scratchStart ->read_watch s bs tx msg fence first q s ->let Layout:=read_watch s bs tx msg fence first q in(forall site name args,Ydx Yh4 name=true ->name<>strlit "extend_memory" ->YN site name args ->forall x p ls rt out z,reached(YdM(Yi f0))h site x ->Y8D s ev rec(ev+n2w 112)%w x ->Layout x ->QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->Y8D s ev rec(ev+n2w 112)%w z/\Layout z) ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Below Init Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaK in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,QkL.YeT s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa5.Yds in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypa x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand s bs tx msg fence first q x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgSX s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8D s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgQ Yhd _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiK5 start x z s site' ev rec args p ls rt out a(proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low q start x z ev rec site' args p ls rt out(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhQC O start x z ev rec site' args p ls rt out bs tx msg fence first(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- exact(Writers site name args W Ne Here x p ls rt out z At(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(watch_frame s bs tx msg fence first q s h Eq Init))
(conj(Yem s h ev MG Buf)Ah)).
Qed.
End QccY.
Module QccZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRQ Qb5 QY QT Qpg QU Q8d QPi QcLt Qb0 Qcx QaJ QZ Qap QaF QaU Qsi Qk3 QQ QjI QbRP Qab Qbl Qao QJ Qac Qb9 Qk7 QaI Ql9 QN Qaq Qas QAs Qam QEs QbmJ QPe QiK Qau Qc1N QTS Qcbi QaR Qb6 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma launch_warm_watch(o x z:S)q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:mapped x ->YH ev ->YfV x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YFh(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->read_watch o bs tx msg fence first q x ->read_watch o bs tx msg fence first q z.
Proof.
intros Mx Fr Px(addr&Key&Rel)Enter Run Flow Old.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2y y z ex(proj1 Mx)Run). }
pose proof(YnU x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame o bs tx msg fence first q x y eq_refl Old)as(Eq&X&Rt&LowQ&base&len&Held&Cell).
pose proof(proj1(YhQG X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct Rt as(h&os&fs&ws&Ptr&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_&Bounds).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yx peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low&Span&Top).
refine(Ygyo y z ev hp a addr v base len Mx Act(conj(Ycg y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
Low Span Top(proj1(Yfk _ _)(proj2(proj1 Gr _ I))_ _ Held)q Cell).
Qed.
End QccZ.
Module Qcca.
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
Import Qjh QwN QaA Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Qaa QaI QaR QN QG Qaz Qam QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yd6 s bs tx key ->Ya s(strlit "addr")key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct(Yf5 s bs tx key(proj2(proj2 Ix))Query)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n(YE bs)+64<=w2n addr ->read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQD(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Key Kaddr(conj RMen(conj(Yi9 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya4 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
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
End Qcca.
Module Qccb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb5 QT Qnm Q8d Qb0 QaJ Qap QAU QbK Qaj QcMC Qrs Qsi QQ Qab Qai QJ Qac Qah Qba6 QcPR Qk7 Qaa QaI QN QG Qam QEs QPe QiK Qau Qcbi Qcca Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QY QRH QaU QVk Q0I QcP2 Qf1 Qx7 Qxo QbU QjI Qao QpP.
Lemma external_site_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->w2n(YE bs)+64<=w2n watch ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup)Above Old.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above(watch_frame o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End Qccb.
