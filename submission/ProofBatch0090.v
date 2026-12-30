From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0009 ProofBatch0063 ProofBatch0081 ProofBatch0083 ProofBatch0016 ProofBatch0089 ProofBatch0041 ProofBatch0023 ProofBatch0082 ProofBatch0080 ProofBatch0057 ProofBatch0047 ProofBatch0051 ProofBatch0060 ProofBatch0054 ProofBatch0013 ProofBatch0020 ProofBatch0077 ProofBatch0055 ProofBatch0073 ProofBatch0030 ProofBatch0036 ProofBatch0022 ProofBatch0018 ProofBatch0079 ProofBatch0005 ProofBatch0014 ProofBatch0043 ProofBatch0007 ProofBatch0042 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0037 ProofBatch0024 ProofBatch0001 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0052 ProofBatch0053 ProofBatch0019 ProofBatch0056 ProofBatch0027 ProofBatch0003 ProofBatch0011 ProofBatch0028 ProofBatch0045 ProofBatch0066 ProofBatch0067 ProofBatch0061 ProofBatch0008 ProofBatch0012 ProofBatch0062 ProofBatch0058 ProofBatch0033 ProofBatch0040 ProofBatch0044 ProofBatch0084 ProofBatch0025 ProofBatch0017 ProofBatch0021 ProofBatch0010 ProofBatch0071 ProofBatch0086 ProofBatch0059 ProofBatch0072 ProofBatch0087 ProofBatch0088 ProofBatch0076 ProofBatch0065 ProofBatch0049 ProofBatch0050 ProofBatch0069 ProofBatch0068 ProofBatch0070 ProofBatch0075 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.coretypes Require option.

Module Q9E.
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
Import QN QQ QU QZ QY Qm4 QdL Qap QQd Q8r QxN QP2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qatv Q1j QqM Q3t Qjz Qanj Qaor Q9C QTV Q82 QCq Q3h Q9D QdL Qbl.
Import QabO QbA Qab QeX QjA Qyr QTi Qf7.
Definition Yt2 {F}(u:state 64 F)parent(fence:word 64):=
forall l data,Yj u parent 88=panSem.Word l ->Yj u l 0=panSem.Word data ->w2n fence<=w2n data.

Theorem Yb7f {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
forall hp old fresh warm,YUE u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall Extra P:word 64 ->Prop,
(forall a,P a ->YaiM bs tx msg((old++fresh)++warm)parent fence a \/Extra a) ->
(forall a,Extra a ->w2n a+8<=w2n hp) ->
(forall l data cap,Yj u parent 88=panSem.Word l ->Yj u l 0=panSem.Word data ->
Yj u l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
forall a,Extra a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
(forall b len,Yef u parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a) ->
Yiy u parent P /\Yuh u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L Extra P Sub BoundX LogX RelX.
pose proof(proj1 L)as(Ptr & _ & Limit & _ & _ & FM & MF & FH & _).
assert(High:w2n hp<=scratchStart)by exact Limit.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
split.
- destruct(Logs u eq_refl hp old fresh warm L)as(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & Apart).
pose proof(Floor l data Slot(proj1 Vec))as Bound.
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a Pa B;destruct(Sub a Pa)as[[A|A]|X];[exact(Apart a A B)| |].
2:{ specialize(BoundX a X);destruct B as[(i & J & ->)|Span].
- rewrite Yq in BoundX by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- destruct(LogX l data cap Slot(proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia)ltac:(lia)a X);lia. }
destruct B as[(i & J & ->)|Span];[rewrite Yq in A by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia)|];lia.
- pose proof(Yb5S u parent previous(Yev u parent previous Pk))as Own0.
destruct Pk as(tab & kk & nn & oo & cc & sz & st & Htab & _).
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
set(Q:=fun a=>YhQ bs tx msg((old++fresh)++warm)a \/(w2n a+8<=w2n fence \/Extra a)).
assert(Below:forall a,Q a ->w2n a+8<=w2n hp).
{ intros a[A|[A|A]];[exact(Ysq u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 L)a A)|lia|exact(BoundX a A)]. }
assert(Incl:forall a,P a ->Q a \/w2n parent<=w2n a).
{ intros a Pa;destruct(Sub a Pa)as[[[[Read|(i & J & ->)]| ->]|Early]|X];[left;now left| | |left;right;now left|left;right;now right];right.
- assert(i<=232)by(unfold Yzi in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Arr:forall keys nodes ord cap size stride,Ymt u tab keys nodes ord cap size stride ->
forall ns,Yj u tab 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,Q a ->YMc u tab stride a).
{ intros keys nodes ord cap size stride Ready ns N40 Heap a[A|A].
- exact(Yc10 u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride Ready ns N40 Heap a A).
- refine(Yeyc u tab keys nodes ord cap size stride a Ready _ ns N40 Heap).
intros k o c K O Cap Small KO.
assert(Seg:Yef u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact Htab|split;[exact K|split;[exact N40|split;[exact O|split;[exact Cap|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct A as[A|X];[|destruct(RelX _ _ Seg a X);[left|right];lia].
destruct C as(owns & Rt & Res);destruct(Res parent previous In _ _ Seg);left;lia. }
assert(D0:Qanj.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yc0w u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yb5t u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(Yas1 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A;exact(Arr keys nodes ord cap size stride R ns Ns Lo a(or_introl A)). }
intros en dst src At D S;right;left.
destruct(Yajn u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite <-Etab;unfold Y8;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(YddO u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:Ymt en tab keys nodes ord cap size stride).
{ refine(YSZ u en tab keys nodes ord cap size stride R(YbN _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
assert(Fields:forall i,i<88 ->Yj en tab i=Yj u tab i).
{ destruct Order as(_ & _ & _ & _ & Top).
intros i Off;unfold Yj;rewrite Mem2;apply Keep;left;rewrite Yq by(pose proof(w2n_lt parent);lia);lia. }
apply(YdWO en tab _ _ Incl).
refine(Ydrk en tab keys nodes ord cap size stride parent Q(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+ intros a A;specialize(Below a A);lia.
+ refine(Ygml en tab keys nodes ord cap size stride Q(path_mapped _ _ _ _ Mu At)D Re _ _).
* intros a A;specialize(Below a A);exists stop;split;[exact Ptr'|lia].
* intros x Hit a A;specialize(Below a A).
refine(YhlF en x tab keys nodes ord cap size stride a(path_mapped _ _ _ _ Mu At)D Re _ _ Hit).
-- exists stop;split;[exact Ptr'|lia].
-- apply(YeAl en tab keys nodes ord cap size stride parent a Re Order);[lia|].
intros ns N LowNode ks nd os c K32 N40 O48 C80 SmallCap.
rewrite Fields in N,K32,N40,O48,C80 by lia.
exact(Arr keys nodes ord cap size stride R ns N LowNode a A ks nd os c K32 N40 O48 C80 SmallCap).
Qed.

Theorem Y4Y {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
forall hp old fresh warm,YUE u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YaiM bs tx msg((old++fresh)++warm)parent fence in
Yiy u parent P /\Yuh u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L P.
refine(Yb7f u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L(fun _=>False)P _ _ _ _).
- intros a A;now left.
- intros a[].
- intros l d c S D K Sm H a[].
- intros b len Seg a[].
Qed.
End Q9E.

Module QGm.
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
Import QN QZ QY Qap Q8r.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QTV.
Import QeX Qf7.
Import Q9E QaR Qar QbW Qa9 QfB Q9B QaG.
Lemma YZk {F}(s t:state 64 F)hp top base specs xs ys:
memory t=memory s ->
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP t base)specs ys ->
(forall r,List.In r xs ->Ybb s hp r) ->(forall r,List.In r ys ->Ybb t top r) ->xs=ys.
Proof.
intros Mem X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
lazymatch goal with Other:YaP t base spec ?peer|-_=>
assert(E:r=peer)by(
assert(A:Yv r=Yv peer)by(
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);unfold Yj in A,B;rewrite Mem in B;congruence);
rewrite <-(Yqh s hp r(Rx r(or_introl eq_refl))),
<-(Yqh t top peer(Ry peer(or_introl eq_refl))),A;
unfold YAQ,YMC,Yj;now rewrite Mem);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Definition Yjs {F}(s:state 64 F)bs tx msg fence first parent:=
forall l data cap,Yj s parent 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
Yj s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
w2n msg+176<=w2n data /\exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap).

Lemma Yad8 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent previous:
YG parent ->Ycp s parent previous ->w2n fence<=w2n msg ->w2n fence<=scratchStart ->
Yjs s bs tx msg fence first parent ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first /\Yt2 s parent fence.
Proof.
intros Fr(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _)FM FS Res.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Res l data cap Slot(proj1 Vec) (proj2(proj2 Vec))Small).
split.
2:{ intros l' data' S D;rewrite Slot in S;injection S as <-;rewrite(proj1 Vec)in D;injection D as <-.
destruct(N.lt_ge_cases(w2n data)scratchStart);[destruct(Res ltac:(lia))|];lia. }
intros u Mem hp old fresh warm Lay.
exists l,data,count,cap;split;[unfold Yj;rewrite Mem;exact Slot|split;[unfold YfF,Yj;rewrite Mem;exact Vec|]].
refine(conj Low(conj Top(conj Pos(conj Fit(conj Gap _))))).
pose proof(proj1 Lay)as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
assert(Lim:w2n hp<=scratchStart)by exact Hi.
intros a A D.
pose proof(YbvM u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent(proj1 Lay)Fr a A)as Band.
destruct D as[(i & J & ->)|Span].
- rewrite Yq in Band by(cbn in J;pose proof(w2n_lt parent);intuition lia).
cbn in J;intuition lia.
- assert(Ha:w2n a+8<=w2n hp)by lia.
destruct(Res ltac:(lia))as(Above & owns & Rt & O).
destruct(YaZf s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YZk u s hp h bs _ _ _(eq_sym Mem)L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YZk u s hp h tx _ _ _(eq_sym Mem)L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YZk u s hp h msg _ _ _(eq_sym Mem)L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
pose proof Fr as(Pf & Roof & _).
destruct A as[[Read|(i & J & ->)]| ->].
+ specialize(Apart a Read);lia.
+ assert(i<=232)by(unfold Yzi in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yq in Ha by(pose proof(w2n_lt parent);change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite Yq in Ha by(change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QGm.

Module QdrR.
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
Import Qad.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD.
Import QuV.
Import QdL QaA.
Import QaG.
Import Qp7 Qbf QKl Qqa Qae.
Theorem YiOi {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YhQ bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->memory t a=memory s a) ->
YjE t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Lay Pt Al Span After Dom Byt Keys Keep.
pose proof Lay as(_ & _ & _ & _ & TxF & _).
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span
(Keys _ ltac:(do 4 right;now left))(Keys _ ltac:(do 3 right;now left))Dom Byt).
intros a A;apply Keep;left;destruct A as[A|[A|[A|(r & b & len & I & Sg & C)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|auto]. }
refine(YfZs s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Live Lay Layt(proj1 Span)After Dom Byt Keys _ _ _).
- intros a[A B];apply Keep;right;lia.
- intros a[A B];apply Keep;right;lia.
- intro Ext;destruct(Ext hp old fresh warm Lay)as(Gr & Ne);split.
2:{ intros r I b len a Sg C;apply Keep;left;right;right;right;exists r,b,len;split;[|auto].
apply in_app_or in I;apply in_or_app;destruct I;[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QdrR.

Module QcYK.
Import Qab.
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
Import QN QT QQ QU QZ QaE QdL QaL Qap QaxV QKb Qm5 QbaU QxN QP2 Qa2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qp7 QdrR QmP Qac Qad QuV QaD QJ.
Definition merge_protected bs tx msg items(parent fence:word 64):footprint:=
fun a=>(YhQ bs tx msg items a \/ w2n a+8<=w2n fence) \/a=(parent+n2w 88)%w.

Theorem YiOl {F}(caller s t:state 64 F)child parent rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in
mapped caller ->Yl s=Yl caller ->
reached Yc0 caller(Yh guestFn_incorporate_child_on_success)s ->
YG parent ->w2n child+280<=w2n parent ->YD s parent ->Ya s(strlit "child")child ->
w2n log+YH<=w2n tx ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yiy s parent R ->Yuh caller R ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->
YjE t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros R M Same Visit Fr Gap Ev Ch After Live Lay Own Union E.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof Lay as(Ptr & Al & Limit & Bs & Tx & FM & MF & FH & _).
pose proof Live as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
assert(Low:forall a,YhQ bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->w2n a+8<=w2n hp).
{ intros a[[[A B]|[[A B]|[[A B]|(r & b & len & I & Sg & A & B)]]]|C];try lia.
pose proof(YOw s hp r b len(proj1(proj1 Gr r I))Sg);lia. }
pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B| ->];[left;now apply Low|right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Away:forall a,R a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[B| ->].
2:{ split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
specialize(Low a B).
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
assert(Gl:globals s=globals caller)by exact(f_equal(@globals 64 F)Same).
assert(Evc:YD caller parent)by(unfold YD;now rewrite <-Gl).
assert(Pc:Yo caller hp)by(unfold Yo;now rewrite <-Gl).
pose proof(YdbL caller s t parent child hp rv R M Visit Fr Gap Evc Ev Ch Pc Limit Band(or_intror eq_refl)Away Own Union E)as All.
destruct(Y9X(Yh guestFn_incorporate_child_on_success)s t hp _
ltac:(vm_compute;reflexivity)Ms Ptr Al Limit E Logic.I)as(top & Pt & At & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byt & _).
refine(YiOi s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp top old fresh warm L
Live Lay Pt At Span After Dom Byt _(fun a B=>All a(or_introl B))).
intros k I;exact(YbD k _(Ybw k 12)(Yh guestFn_incorporate_child_on_success)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 Ms)E).
Qed.
End QcYK.

Module QoU.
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
Import QN QQ QU QY Qm4 QdL Qap QQd QxN QP2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import QeX QjA Qf7.
Import Q9E QGm Qp7 QcYK Qar Qaq QmP QfB Qac Qad.
 
Definition YcJ {F}(x:state 64 F)parent b len:=
Yef x parent b len \/
exists l cap,Yj x parent 88=panSem.Word l /\Yj x l 0=panSem.Word b /\
Yj x l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n b<scratchStart /\len=8*cap.

Theorem Yj1x {F}(x s:state 64 F)child parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
mapped x ->Yl s=Yl x ->
YG parent ->w2n child+280<=w2n parent ->Ya x(strlit "child")child ->
Yd0 x parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn x bs tx msg fence first[(parent,previous)] ->Ycp x parent previous ->
Yjs x bs tx msg fence first parent ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->Yat(YcJ x parent)r) ->
exists hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in
Yiy s parent R /\Yuh x R.
Proof.
intros M Same Fr Gap Ch I C Full Logs(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _)Apart.
destruct(YzW x _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
assert(High:w2n hp<=scratchStart)by exact Limit.
destruct(Yad8 x bs pl rows n bo arr tx log builder msg fence first parent previous Fr Full FM ltac:(lia)Logs)as(Own & Floor).
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 F)Same).
assert(Gl:globals s=globals x)by exact(f_equal(@globals 64 F)Same).
assert(New:Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk x s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm(proj1 Lay)
_ Al(conj(N.le_refl _)Limit)_ _(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_).
- unfold Yo;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem. }
exists hp,old,fresh,warm;split;[exact New|].
set(Extra:=fun a=>exists r b len,List.In r L /\YV r b len /\YA b len a).
assert(Clear:forall b len,YcJ x parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
{ intros b len Seg a(r & c & k & J & Sg & A & B);destruct(Apart r J b len c k Seg Sg);lia. }
set(R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence).
enough(Both:Yiy x parent R /\Yuh x R).
{ split;[unfold Yiy,YfF,Yj;rewrite Mem;exact(proj1 Both)|exact(proj2 Both)]. }
refine(Yb7f x child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
C(or_introl eq_refl)Full M Fr Gap Ch I Own Floor hp old fresh warm Lay Extra R _ _ _ _).
- intros a[[B|B]|B];[|left;now right|left;left;now right].
destruct B as[B|[B|[B|(r & b & len & J & Sg & A)]]].
+ left;left;left;left;now left.
+ left;left;left;left;right;now left.
+ left;left;left;left;right;right;now left.
+ apply in_app_or in J as[J|J];[right;exists r,b,len;auto|].
left;left;left;left;right;right;right;exists r,b,len;auto.
- intros a(r & b & len & J & Sg & A & B).
pose proof(proj1(Ext hp old fresh warm New))as Gr.
pose proof(YOw s hp r b len(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Sg);lia.
- intros l d cap Slot D K Sm H;apply Clear;right;exists l,cap;auto 8.
- intros b len Seg;apply Clear;now left.
Qed.
End QoU.

Module Qa05.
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
Import QY QoU QZ Qap Qf7 Qbp QqM QeX QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.

Import QaE.

Definition YaPc {F}(s:state 64 F):Prop:=
forall ev,YD s ev ->forall l data,Yj s ev 88=panSem.Word l ->
Yj s l 0=panSem.Word data ->Yj s l 16<>panSem.Word(n2w 1).

Lemma YaML {F}(a out:state 64 F)ev rec:
YD a ev ->(forall e,YD out e ->e=ev) ->
YaPc a ->YG ev ->Ycp a ev rec ->
(forall x,YdW a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
YaPc out.
Proof.
intros Active Unique Big(Pf & Roof & _)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros e E q b P D Z;rewrite(Unique e E)in P.
unfold Yj in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yj in Slot;rewrite Slot in P;injection P as <-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exact(Big ev Active v b Slot D Z).
Qed.
End Qa05.

Module QUZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh Qav.

 
Definition Yyx {F}args(b en:state 64 F):=
exists vs body ls rt,extra.OPT_MMAP(eval b)args=Some vs /\lookup_code(code b)(strlit "process_unchecked_system_transaction")vs=Some(body,(ls,rt)) /\en=set_locals ls(dec_clock b).
Lemma YlsG {F}args(b e1 e2:state 64 F):Yyx args b e1 ->Yyx args b e2 ->e1=e2.
Proof. intros(v1 & b1 & l1 & r1 & A1 & L1 & ->)(v2 & b2 & l2 & r2 & A2 & L2 & ->);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as <- <- <-;reflexivity. Qed.

Theorem YcOv {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\Yl en=Yl b /\Yyx args b en /\(en=sys \/Y0G args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|left;exact(YaED(set_locals ls(dec_clock t))sys(proj1 M)Body)]].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Run)]].
+ split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|]].
right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]].
Qed.

Import Qdm QaN Qb2.
 
End QUZ.

Module QdA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.

Import Qku QyZ QbQ.
Open Scope N_scope.

 
Fixpoint parked_buffers(m:QLr.YCi)(upper:word 64)(fs:list(word 64*word 64)):bool:=
match fs with
|(c,rc)::rest=>
match rest with
|(p,rp)::_=>let mark:=Y8 m rc 56 in
(scratchStart<=?w2n(Y8 m p 24)) && (w2n(Y8 m p 32)<=?w2n(Y8 m p 40)) &&
(w2n(Y8 m p 24)+w2n(Y8 m p 40)<=?w2n mark) && (w2n mark<=?w2n upper) &&
parked_buffers m mark rest
|[]=>true
end
|[]=>true
end.

Lemma YgBx m u u' fs:parked_buffers m u fs=true ->w2n u<=w2n u' ->parked_buffers m u' fs=true.
Proof.
destruct fs as[|(c,rc)rest];[auto|];cbn[parked_buffers].
destruct rest as[|(p,rp)rest'];[auto|].
rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A & B) & C) & D) & E)Le;repeat split;try assumption;lia.
Qed.

 
Fixpoint parked_buffer_cells(fs:list(word 64*word 64))(a:word 64):Prop:=
match fs with
|(c,rc)::rest=>
match rest with
|(p,rp)::_=>a=(rc+n2w 56)%w \/a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells rest a
|[]=>False
end
|[]=>False
end.

Lemma YeP3(m m':QLr.YCi)u fs:
(forall a,parked_buffer_cells fs a ->m' a=m a) ->parked_buffers m u fs=true ->parked_buffers m' u fs=true.
Proof.
revert u;induction fs as[|(c,rc)rest IH];intros u Keep;[auto|].
destruct rest as[|(p,rp)rest'];[auto|].
cbn[parked_buffers].
unfold Y8 in *;rewrite !Keep by(cbn;tauto).
rewrite !Bool.andb_true_iff;intros(H & Rest);split;[exact H|].
apply IH;[intros a A;apply Keep;cbn;tauto|exact Rest].
Qed.

 
Lemma Yc1i m u c rc p rp rest:
parked_buffers m u((c,rc)::(p,rp)::rest)=true ->
let mark:=Y8 m rc 56 in
scratchStart<=w2n(Y8 m p 24) /\w2n(Y8 m p 32)<=w2n(Y8 m p 40) /\
w2n(Y8 m p 24)+w2n(Y8 m p 40)<=w2n mark /\w2n mark<=w2n u /\parked_buffers m mark((p,rp)::rest)=true.
Proof.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A & B) & C) & D) & E);auto.
Qed.

 
Definition YbL {F}(start s:state 64 F):=exists ev rec tail root stack,
Yaw s ev rec /\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack /\parked_banks(memory s)tail=true /\
Yab s ev /\
exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory s)fp((ev,rec)::tail)=true.

Lemma YbUb {F}(start s:state 64 F):YbL start s ->YRD start s.
Proof. intros(ev & rec & tail & root & stack & S & N & C & L & B & _);exists ev,rec,tail,root,stack;auto. Qed.

 
Lemma YdLc {F}(s:state 64 F)fp c rc p rp rest:
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->Yab s p.
Proof.
intros Fp Chk;destruct(Yc1i _ _ _ _ _ _ _ Chk)as(A & B & C & D & _).
exists fp;split;[exact Fp|split;[exact A|split;[exact B|lia]]].
Qed.

 
Lemma Yj5Z {F}(s t:state 64 F)fp c rc p rp rest:
parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rc 56)) ->
(forall a,a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells((p,rp)::rest)a ->memory t a=memory s a) ->
Yab t p /\
exists fp',FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\parked_buffers(memory t)fp'((p,rp)::rest)=true.
Proof.
intros Chk Fp Keep;destruct(Yc1i _ _ _ _ _ _ _ Chk)as(A & B & C & D & E).
assert(L:forall i,i=24 \/i=32 \/i=40 ->Y8(memory t)p i=Y8(memory s)p i).
{ intros i I;unfold Y8;rewrite Keep;[reflexivity|destruct I as[->|[->| ->]];tauto]. }
split.
- exists(Y8(memory s)rc 56);split;[exact Fp|];rewrite !L by tauto;split;[exact A|split;[exact B|exact C]].
- exists(Y8(memory s)rc 56);split;[exact Fp|].
apply(YeP3(memory s)(memory t));[intros a Ca;apply Keep;tauto|exact E].
Qed.

 



 



Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QbV QvX.
Import Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import Qs4 QcZ.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel.
Import Qcc QQ QHG QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac.
Import Qs9 Qq1.
Import QaQ Qcl Qav Qeh Qbl Qaf QG.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import QaF QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw QaS QlZ.
Import QXZ Q3i QCq Qyr QwF QZf QbA.
Import Q3C Q1j QXO QLw QSA QBm QxN QKd QaL QfB Qad.
Import QqM Q1k Qjz.
Import Qa7.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import QsG Qjp QjL QbS Qq7 Qbh Qeq Qbq.
Import QAB Qkc Qbj.
Import QnQ Qia Qgw QpG.

Lemma Yj5U fs a:parked_buffer_cells fs a ->
(exists c rc,List.In(c,rc)fs /\a=(rc+n2w 56)%w) \/(exists p r i,List.In(p,r)(List.tl fs) /\(i=24 \/i=32 \/i=40) /\a=(p+n2w i)%w).
Proof.
induction fs as[|(c,rc)rest IH];[intros[]|].
destruct rest as[|(p,r)rest'];[intros[]|].
intros[A|[A|[A|[A|More]]]].
- left;exists c,rc;split;[left;reflexivity|exact A].
- right;exists p,r,24;split;[left;reflexivity|split;[left;reflexivity|exact A]].
- right;exists p,r,32;split;[left;reflexivity|split;[right;left;reflexivity|exact A]].
- right;exists p,r,40;split;[left;reflexivity|split;[right;right;reflexivity|exact A]].
- destruct(IH More)as[(c' & rc' & I & E)|(p' & r' & i & I & Ii & E)];[left;exists c',rc';split;[right;exact I|exact E]|].
right;exists p',r',i;split;[|exact(conj Ii E)].
cbn[List.tl]in I|-*;destruct rest' as[|q rest''];[destruct I|right;exact I].
Qed.

 
Lemma YeP2 root stack ev rec tail a:
nested_frames root stack((ev,rec)::tail) ->parked_buffer_cells((ev,rec)::tail)a ->YMr ev rec a.
Proof.
intros N C;destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Tail:forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r /\w2n r+104<=w2n p /\w2n p+280<=2965299200).
{ intros p r I;destruct(Ylf _ _ _ _ _ N p r I)as(Hr & Fp).
pose proof Fp as(_ & Rp & _);change scratchEnd with 2965299200 in Rp.
assert(G:w2n r+104<=w2n p).
{ clear -N I;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E I.
induction N as[ev0 root0 Frame0 Gap0|root0 stack0 parent prev tail0 child rec0 Old IH Frame0 Below Gap0];intros ev rec tail E I;
injection E as E1 E2 E3;subst;[destruct I|].
destruct I as[Eq|In];[injection Eq as <- <-;destruct(YaJ _ _ _ Old)as((_ & Pg & _) & _);exact Pg|exact(IH parent prev tail0 eq_refl In)]. }
lia. }
assert(Off:forall b i,w2n b+i<dimword 64 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i B;apply Yq;exact B).
destruct(Yj5U _ _ C)as[(c & rc & [E|I] & ->)|(p & r & i & I & Ii & ->)].
- injection E as <- <-;split;[left;exists 56;split;[lia|reflexivity]|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail c rc I)as(H1 & H2 & H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail p r I)as(H1 & H2 & H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia.
Qed.

 
Lemma YdK9 {F}(s t:state 64 F)root stack ev rec tail u u':
nested_frames root stack((ev,rec)::tail) ->YdV s t ev rec ->w2n u<=w2n u' ->
parked_buffers(memory s)u((ev,rec)::tail)=true ->parked_buffers(memory t)u'((ev,rec)::tail)=true.
Proof.
intros N Obs Le Chk;apply(YgBx _ u);[|exact Le].
apply(YeP3(memory s));[|exact Chk].
intros a A;exact(Obs a(YeP2 root stack ev rec tail a N A)).
Qed.
End QdA.

Module Qqu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QdO.
Import QKc QUS QzF Q9w QTx Qh8 Qdi.
Import QuS Qep QcE QeL Qbr Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.

Import Qpu Qgb Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qa8 Qbl Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QbA QcK Qgn Qaj QgB QiX QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.

Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import Qc6 Qai Qao Qaw Qcy.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QBw QMz QbQ.
Import QUc QsD QaN.

Import QdA QTM QbE.

Open Scope N_scope.

 
Definition YbUe {F}(start x:state 64 F):=YbL start x /\YE4(dec_clock x).

 
Theorem Yecb {F}(start head:state 64 F)cut:
YbUe start(Qcy.YcY head) ->
(forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut<=clock y ->
YbUe start x ->YbUe start y) ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<=clock x ->YbUe start x.
Proof.
intros Seed Step x Past;induction Past as[|x y Past IH On Run];intros Active Time;[exact Seed|].
pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock x))with(clock x-1)in Cl.
exact(Step x y Past On Run Active Time(IH On ltac:(lia))).
Qed.

Lemma YhHi {F}(start x:state 64 F):YbUe start x ->YRD start x.
Proof. intros(B & _);exact(YbUb start x B). Qed.



Import Qjf.
Import Qku QDb Qia.

 
Lemma YhHn {F}(start s t:state 64 F)k:
mapped s ->YbL start s ->Y7 s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
(forall ev,YD t ev ->Yab t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(YabV s t k ->YbL start t) ->YbL start t.
Proof.
intros M(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks & Buf & fp & Fp & Chk)Arena Run Work BufT Mono Rest.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Ybv1 s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(YTB start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YaP2 s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt.
pose proof Bt as(fp' & Fp' & _).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(YdK9 s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.

 
Lemma YbnP {F}(start x:state 64 F):YbL start x ->YbUe start x.
Proof.
intros H;split;[exact H|].
destruct H as(ev & rec & tail & root & stack & Live & Nest & _ & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Live)|exact Buf]]].
Qed.

 
Lemma Yc9K {F}(start s:state 64 F):YmQ s ->YcHn start s ->
(forall ev,YD s ev ->Yab s ev) ->YbL start s.
Proof.
intros(p & r & E & R & Tag)(ev & rec & tail & root & stack & S & Nest & Ch & Launch)Buf.
destruct(proj1 S)as(Ev & Cur & _);unfold YD in Ev;rewrite E in Ev;injection Ev as <-;rewrite R in Cur;injection Cur as <-.
pose proof(Ylb s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
pose proof(Buf p E)as Bp;pose proof Bp as(fp & Fp & _).
exists p,r,[],root,stack;split;[exact S|split;[exact Nest|split;[exact Ch|split;[exact Launch|split;[reflexivity|split;[exact Bp|]]]]]].
exists fp;split;[exact Fp|reflexivity].
Qed.

Import Qeo QZg Qk7 Qku QK7 Qn1 Qxx QbS QcY Qaj Qau Qgw QBw QbZ QaN Qji.
Import QaeM QVa.
Import QUc.

 
Definition Ycgc {F}(start:state 64 F)lower:=forall head x y j,
reached QG.entry_call start driver head ->driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->YbL start y.

 
End Qqu.

Module Q8w.
Import QmP.
Import Qb2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE Qai QaQ QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qaj Qab.
Import QUZ QaXL Qlz Qdm QaN Qqu Qji Qku Qcy QdA QbQ Qlg.
Import panLang.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Lemma YfzO input ctxt s0 k b sys fin lower rv head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Yyx Yk9 b sys ->
reached QG.entry_call start body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys driver head ->
exists n,Yys 1 head=Some n /\ n<=30000002.
Proof.
intros D start Site Entry At U P Cut Run H.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YfYN input ctxt s0 k sys fin rv lower D At Run Cut U P)
as(b' & first & frame & rec & fee & n & B & R & Order & _ & _ & Entries).
assert(b'=b)by exact(YfZ start b' b(proj1 M)B Site);subst b'.
assert(first=sys).
{ destruct Order as[E|Before];[exact E|exfalso].
destruct beacon_call_shape as(S & A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk9)YqL)b body first)
by(rewrite <-A,<-S;exact R).
destruct(YcOv Yk9 YqL b first(path_mapped _ _ _ _ M Site)R')as(en & _ & _ & E & W).
assert(en=sys)by exact(YlsG _ _ _ _ E Entry);subst en.
destruct W as[<-|(v & mid & t & Ev & _ & Cl & _ & Rs)];[lia|].
pose proof(YaH _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev);lia. }
subst first;destruct(Entries head H)as(_ & _ & Meter & Max & _);exists n;split;[exact Meter|lia].
Qed.

Lemma Yfuh {F}(start head:state 64 F):
(exists n,Yys 1 head=Some n /\ n<=30000002) ->
(forall ev,YD head ev ->Yab head ev) ->
YRD start(YcY head) ->YbL start(YcY head).
Proof.
intros(n & Pot & _)Buf B.
apply(Yc9K start(YcY head)(YaRO head n Pot)(Yftd _ _ B)).
exact Buf.
Qed.

Import QOF Qf7 QaR QY Qk7 QTj Qxg QeX Qbh Q61 QqM Qac Qaa.

 
Definition YHx {F}(head:state 64 F):=
forall ev rec,YD head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
exists l,Ycp head ev rec /\YBC head ev rec l /\Yj head ev 88=panSem.Word l /\
(forall a,YdW head ev a ->scratchStart<=w2n a) /\
Yj head l 16=panSem.Word(n2w 4) /\
(forall data,Yj head l 0=panSem.Word data ->scratchStart<=w2n data).

Theorem Yft0 input ctxt s0 k lower head bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->
(exists n,Yys 1 head=Some n /\ n<=30000002) ->
Y15 head ->YZ head bs tx msg fence first owns ->
YHx head ->YuN start(YcY head)bs tx msg fence first.
Proof.
intros D start U P At Time(n & Credit & _)Place Rt Fields.
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(YaRO head n Credit)as Root.
pose proof(Ye8g start(YcY head)Root
(YbTM input ctxt s0 k lower head D Un Pn At ltac:(lia)Root Place))as B.
split.
- apply(Ye2T start(YcY head)Root B).
intros ev rec Ev Cur.
destruct B as(ev0 & rec0 & tail & root & stack & S & N & Ch & L & Pk).
pose proof S as((A0 & C0 & _) & _).
unfold YD in A0,Ev;rewrite Ev in A0;injection A0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Fields ev rec Ev Cur)as(l & Ph & Pl & L88 & _).
assert(Mi:mapped(YcY head))by exact Mh.
destruct(Yaxc head(YcY head)ev rec eq_refl Mh Mi Ph)as(Pi & _).
exists l;split;[exact S|split;[split;[exact Pi|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Pl|exact L88]]].
- intros ev rec tail(E' & R' & Ch).
pose proof Root as(p & r & E & R & Tag).
assert(E2:FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))by exact E'.
assert(R2:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by exact R'.
rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
pose proof(Ylb(YcY head)p r _ Ch _(spill_root(YcY head)p r Tag))as Eq;injection Eq as ->.
assert(Ri:YZ(YcY head)bs tx msg fence first owns).
{ apply(Yiz head(YcY head)bs tx msg fence first owns Rt eq_refl eq_refl);
intros;reflexivity. }
apply(YkJ9(YcY head)bs tx msg fence first owns p r Ri).
destruct(Fields p r E R)as(l & _ & _ & _ & Scr & _);exact Scr.
Qed.
End Q8w.

Module QblB.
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
Import QN QbXP QbGt QuV Qp7 Qr3 Qar QbW QzN.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Theorem YafV {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R:
let Rows:=Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
Rows L ->Rows R ->
exists keep,Rows keep /\forall q,List.In q keep ->List.In q L /\List.In q R.
Proof.
intros Rows(prior & (rn & A) & Floor) (other & (rn' & B) & _).
destruct(YdBt s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A)) (ex_intro _ rn'(ex_intro _ R B)))as(small & Meet & Spec).
destruct Meet as(m & all & Key & Cap & Dir & Hist & RM & OH & _).
destruct A as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct B as(_ & _ & _ & _ & _ & _ & Ext' & Cv').
destruct(YdQ7 small L)as(keep & I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj1(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+ intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
* intros q Hit;exact(Each q(Sub q Hit)).
* intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
* intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+ intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;apply I in Hit as(J & Reg);split;[exact J|].
destruct(Cv' _(proj2(proj1(Spec _)Reg)))as(r & K & Eq).
destruct RM as(hp & old & fresh & warm & Lay).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(proj1(proj1(Ext' hp old fresh warm Lay))r(in_or_app _ _ _(or_introl K))))as T.
now rewrite <-(Ya6 s hp hp r q T Q Eq).
Qed.
End QblB.

Module QaEH.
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

Import Qb9E Qxu QLx QY QT QU Qgw Qfq Qb8 QeJ QZ QaxW Qap Qf7 QbQ Q1w QQ QxN QN QaiR Qet Qaw Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Definition YbJA(ev rec a:word 64):=
(exists off,off<64 /\a=(rec+n2w off)%w) \/w2n ev<=w2n a.

Lemma Yjx0 {F}(s:state 64 F)ev rec:
YG ev ->scratchStart<=w2n rec ->Ycp s ev rec ->
Yiy s ev(YbJA ev rec).
Proof.
intros Fe Rlo(tab & keys & nodes & ord & cap & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yq;cbn in I;change(dimword 64)with 18446744073709551616 in *;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1 & S2).
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[(off & Off & E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in * by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+ destruct(S2 Low(c-1)ltac:(lia))as((hp & _ & End & Limit) & _).
change(w2n Yy)with scratchStart in Limit;lia.
+ specialize(S1 High);lia.
- lia.
Qed.

Import QOF.
Lemma Yfiq {F}(s t:state 64 F)ev rec l:
Yiy s ev(YbJA ev rec) ->Yj s ev 88=panSem.Word l ->
Yj t ev 88=panSem.Word l ->
(forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i) ->
Yiy t ev(YbJA ev rec).
Proof.
intros(l0 & data & count & cap & Old & (V0 & V8 & V16) & Rest)L T Keep.
rewrite L in Old;injection Old as <-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.


Definition YK4 {F}(s:state 64 F)ev rec l:=
(w2n rec+104<=w2n l /\Yiy s ev(YbJA ev rec)) /\
YBC s ev rec l /\Yj s ev 88=panSem.Word l.

Lemma Yazm {F}(s:state 64 F)ev rec tail l:
YG ev ->xinv ev rec tail l s ->YK4 s ev rec l.
Proof.
intros Fe(S & (Act & _) & Pl & L).
split;[split;[|exact(Yjx0 s ev rec Fe(Ycz s ev rec S)Act)]|exact(conj Pl L)].
destruct Act as(tab & keys & nodes & ord & cap & size & stride & _ & _ & (O1 & O2 & O3 & O4 & _) & _ & Rb & Lh & _).
specialize(Lh l L);lia.
Qed.

Definition Y1p {F}(en:state 64 F)ev rec l(s:state 64 F):=
(Yaw s ev rec /\YK4 s ev rec l) /\Yab s ev /\Y7 s /\
YdV en s ev rec /\Yhd en s ev rec.

Lemma YeaK {F}(en s t:state 64 F)ev rec l entry rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Y1p en ev rec l s ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
Y1p en ev rec l t.
Proof.
intros M Fe Gap E Log((Sx & (Lo & Own) & Plx & L88) & Bf & Ba & Obs & Gas)Run.
pose proof(Ycz s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Ba as(cursor & fb & sb & (Hc & Fb & Sb) & (A1 & Lim & A3 & A4 & A5 & Ac & A7 & A8)).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,YbJA ev rec a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[(i & I & ->)|Hi];right;[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
change scratchStart with(w2n Yy)in Lim.
destruct(YaMg s t ev entry cursor rv(YbJA ev rec)M Fe Hc Lim Band
ltac:(right;rewrite Off by lia;lia)Own E Log Run)as(OwnT & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;exact A).
assert(Kg:forall k,List.In k YbTT ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YcHz s t _ k(proj1 M)I Run)).
assert(St:Yaw t ev rec).
{ apply(YcPP s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;left;exists off;split;[exact O|reflexivity]. }
split.
- split;[exact St|split].
+ exact(conj Lo OwnT).
+ split.
* intros b0 c0 B0 C0;apply Plx;unfold Yj in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
* unfold Yj in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(Yio s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yj;apply Kev;unfold Ymm in I;rewrite Off by lia;lia|exact Bf]|].
split.
+ destruct Own as(l0 & data & count & c & L0 & Words & Sl & Lp & Pos & Fit & Span & _).
assert(Fls:YFi s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YcHy s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop & (d & n & c' & Hst & Hi & _) & _ & Growth & Alg & _).
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
specialize(Alg Ac);repeat split;try lia;assumption.
+ split.
* intros a A;rewrite Keep;[exact(Obs a A)|destruct A as([L|Hi] & _);[now left|right;lia]].
* refine(Yph en s t ev rec Gas St _);intros i I;apply Kev;rewrite Off by lia;lia.
Qed.
End QaEH.

Module QaYN.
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

Import QbL Qd6 QaEH Qxu QLx Qom QY QT Qfq QhS QZ Qap QbV Qxp QBF QxX Qahi Qac6 QQ QbS Qat QjM Qab Qd9 Qao QJ Qbv Qaa QN QG Qk5 Qam Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma YcFr {F}(x t:state 64 F)ev rec l:
YG ev ->YK4 x ev rec l ->
(forall i,List.In i[8;88;232] ->Yj t ev i=Yj x ev i) ->
(forall a,w2n rec+104<=w2n a<w2n ev ->memory t a=memory x a) ->
YK4 t ev rec l.
Proof.
intros Fe((Low & Own) & Pl & L)K W.
assert(Lt:Yj t ev 88=panSem.Word l)by(rewrite K by(cbn;auto);exact L).
split;[split;[exact Low|]|split;[intros b c B C;apply Pl;rewrite<-K by(cbn;auto);assumption|exact Lt]].
refine(Yfiq x t ev rec l Own L Lt _).
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I;apply W;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma YeGR {F}(start en:state 64 F)ev rec l:
mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->
forall site f args,YawE f=true ->YJ site f args ->
YcC(Yh guestFn_op_log)en(Y1p en ev rec l)site f args.
Proof.
intros Ms Root M Fe Gap site f args B Here x p ls rt r t At((Sx & Logs) & Bf & Ba & Ox & Gx)Enter Body Fl.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgkJ start en rec[]ev rec[]Cs Root M(single_frame ev rec Fe Gap)site f args B Here x p ls rt r t At
(conj Sx(conj Bf(conj Ba Ox)))Enter Body Fl)as(St & Bt & At' & Ot).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Ycz x ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Finish:YK4 t ev rec l ->Yhd en t ev rec ->Y1p en ev rec l t)
by(intros A G;exact(conj(conj St A)(conj Bt(conj At'(conj Ot G))))).
assert(Same:memory t=memory x ->Y1p en ev rec l t).
{ intro Mem;apply Finish.
- apply(YcFr x t ev rec l Fe Logs);intros;unfold Yj;now rewrite Mem.
- refine(Yph en x t ev rec Gx St _);intros;unfold Yj;now rewrite Mem. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->Y1p en ev rec l t).
{ intros Name.
assert(Se:YcE f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct Logs as((Low & Own) & Pl & L).
destruct(Y1I _ en ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Pl L))Enter Body Fl)as(_ & Pt & Lt).
apply Finish.
- split;[split;[exact Low|]|exact(conj Pt Lt)].
refine(Yfiq x t ev rec l Own L Lt _).
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:Yls ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:Ytw x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(YBk _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- refine(YaXe _ en ev rec M Fe Gap site f args _ Here x p ls rt r t At Gx Enter Body Fl).
destruct Name as[->|[->| ->]];[left|right|left];reflexivity. }
apply Ymf in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(YAp x t _ args p ls rt r YbJz(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YaRt _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & -> & Arg & ->).
destruct(YdK(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & _ & _ & _ & _ & Mem & G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
apply Finish.
+ apply(YcFr x t ev rec l Fe Logs).
* intros i I;unfold Yj;apply Hz;[rewrite Off by(cbn in I;intuition lia);lia|..];
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in I;intuition lia);cbn in I;intuition lia.
* intros a Range;apply Hz;[lia|..];intro Eq;subst a;rewrite Off in Range by lia;lia.
+ exact(YX4 start en ev rec Ms Fe Gap u t amount rv Hit Mu Gx Sx Bf Ba Arg Small Body).
- exact(Same(proj1(YAp x t _ args p ls rt r YbQP(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.
End QaYN.

Module Qabt.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh Qap Qj7 Qko QaF QZ QY QaV QbF QaE QQ QG Qaf QJ Qao Qa3 QdW Qac QbZ QN QT Qaa QLw Qs6 QcW.
Open Scope N_scope.

Import QxG QQs Qo6 QKo QhN Qah Qce QbU Qcr.




 
Theorem Yktg input ctxt s0 k site x child args b ls rt outcome y off :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst = Some s0 ->
reached QG.entry_call(set_clock k s0)site x ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
YD x child -> YG child -> (off=168 \/ off=176) ->
evaluate(b,set_locals ls(dec_clock x))=(outcome,y) -> Yaf outcome ->
Yj y child off = Yj x child off.
Proof.
intros D At Call Entry Active Fr Off Run Flow.
assert(C : code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ At)as Code.
assert(Body : b=YgL).
{ rewrite(Qcr.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
assert(High : scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Low & Bound & _);change scratchEnd with 2965299200 in Bound.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YarB input ctxt s0 k site x args ls rt child(child+n2w off)%w
outcome y D At Call Entry Active Fr High(or_intror(ex_intro _ off(conj(or_introl Off)eq_refl)))
(YZQ _ High)Run Flow).
Qed.
End Qabt.

Module QaLj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qns QpM Qao Qce QbU Qb1 Qbq Qau Qfc QZ QY QdH Qcl QaM Qaa QJ Qaf QG QQ QN QT Qab Qft QU Qaj Qai Qbl Qa2.
Import Qag Qac QaQ QcgW QLG QiN QWv QJh QabH Qmc QkO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qyc Qaq6 Q6n QhN Qbe Qcv.
Import Qaeh Q5T Qch Qax Qbcc QSP QrW QaR QyY Qad Qhz QcZ Qae QaE QaF.
Definition YfNw(f:funname):=bool_decide(f=strlit "set_delegation").
Example delegation_body_origin:
forallb(YqF Ybqj YfNw)(functions guestAst)=true /\
forallb(YaE(YhI Ybqj(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ydrf {F}(en entry:state 64 F):
code en=Yi ->reached YaX en Ycy entry ->Yx entry=Yx en.
Proof.
intros C At;destruct delegation_body_origin as(Decl & Parents).
destruct(Ygb Ybqj(fun _=>false)YfNw Decl Parents
YaX en entry Ycy C eq_refl eq_refl At eq_refl)
as(site & caller & Prior & _ & [No|(f & args & ls & rt & Tag & Here & Call & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exact(YaAE en caller site args C Prior Here).
Qed.

Definition YaUM {F}(en:state 64 F)msg:=exists key hp,
Yo en hp /\w2n msg+176<=w2n hp /\sourceBase<=w2n key /\w2n key+27<=w2n hp /\Yj en msg 32=Word key.




Theorem Yen2 {F}(en entry:state 64 F)ev msg:
mapped en ->YD en ev ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
reached YaX en Ycy entry ->YaUM en msg ->Yebs entry.
Proof.
intros M E Dom Cell At(key & hp & Ptr & Bound & Low & High & Slot).
pose proof(Ydrf en entry(proj1 M)At)as Data.
assert(Mem:memory entry=memory en)by exact(f_equal fst Data).
assert(Gl:globals entry=globals en)by exact(f_equal snd Data).
assert(R:eval entry Y7g=Some(ValWord msg)).
{ change(eval entry(Yf3 112)=Some(ValWord msg));apply(YeC entry ev 112 msg);
[rewrite Gl;exact E|rewrite(YbN _ _ _ _ At);exact Dom|unfold Yj;rewrite Mem;exact Cell]. }
exists msg,key,hp;split;[exact R|split;[unfold Yo;rewrite Gl;exact Ptr|split;[exact Bound|split;[exact Low|split;[exact High|unfold Yj;rewrite Mem;exact Slot]]]]].
Qed.
End QaLj.

Module QXq.
Import Base.
Import words alignment.
Import lemmas.

Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ.
Open Scope N_scope.
Lemma YaHl {F} (s:state 64 F)parent :
mapped s -> YG parent ->
forall i,i+8<=280 ->i mod 8=0 -> memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low & Hi & Al)i Fit Mod;rewrite D.
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yq parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
End QXq.

Module QdrS.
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
Import QT QN QZ QaF QaJ QaY QaB Qp5 QU QaaL QjW Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QPr.
Import QtO QmI QbR8 Qfo Qav QaL QQ.
Import extra.
Import alist.
Lemma YjOJ {F} f args(s t:state 64 F)r:
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YWf r ->r=None.
Proof.
intros E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[[| | | |v| |]|]u];try solve[injection E as <- <-;contradiction].
destruct(negb _);injection E as <- <-;[contradiction|reflexivity].
Qed.
Theorem Yi4o {F}(s t:state 64 F)bs frame r:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 ->
(forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
evaluate(YvQ,s)=(r,t) ->YWf r ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bl Fit Cells Run Good Held;pose proof(YjOJ _ _ s t r Run Good)as ->.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct(YbJX s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(O:Ya en(strlit "offset")(n2w 1))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
exact(proj2(YW7 en z bs(n2w 1)a val Bl O Fit(Cells a Own)Body)).
Qed.
End QdrS.

Module QcYL.
Import finite_map.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbFZ QaM Ql7 QaD3.
Import Qb8X QNy QdrS QmI QeY Qah QOM.
Import QeP Qiw Q5s QbfL.
Theorem YjsE input ctxt s0 k b s low bs frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YaW b ->
YaG low(globals b) ->(forall a,cells frame a ->w2n a+8<=low) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 ->
(forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
caller_path(YuD(strlit "txroot"))tx_root_allocation s YaW b ->
YlA YaW b(fun u=>holds frame(memory u))Yca2 ->
holds frame(memory b) ->holds frame(memory s).
Proof.
intros D start Sites At Floor Bound Bl Fit Apart Cut Other Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
apply(YeE7 YaW b frame YfGG(YuD(strlit "txroot"))YfGF
tx_root_allocation s YaW b C);try assumption;try apply lr0;try exact contextual_prefix_checked.
- intros p H;apply YafX;apply Bool.orb_true_iff in H as[Lit|Pure];[apply Yju0 in Lit;subst p|exact(YbuA _ _ _ _ Pure)].
intros u v r Site Run Good Own.
destruct(Yam _ _(proj1 QeY.block_pointer_after_init)YaW b _ u C eq_refl Site)as(_ & Same).
apply(Yi4o u v bs frame r(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site)));try assumption;rewrite Same;exact Bl.
- intros site caller f args body ls rt Trace Here Check Entry.
pose proof(Yac _ _ _ _ Trace)as Visit.
pose proof(YeP _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
apply Bool.orb_true_iff in Check as[W|Reader].
2:{ exact(YaTE YaW b _(returning_memory_reader 8)site caller f args body ls rt C
(YaRl YaW b frame 8 C)Trace Here Reader Entry). }
pose proof Entry as(vs & _ & Lookup & _);rewrite(YcV _ _ _ _ C Trace)in Lookup.
apply Bool.orb_true_iff in W as[Paid|Fresh].
+ destruct(bool_decide(f=strlit "decode_transaction"))eqn:Test.
* apply bool_decide_spec in Test;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yh guestFn_decode_transaction)by(eapply(Yai b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YhHN input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
* apply(Other site caller f args body ls rt Trace Here);[unfold Yca2;rewrite Paid,Test;reflexivity|exact Entry].
+ apply bool_decide_spec in Fresh;subst f.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yh guestFn_state_fresh_tx)by(eapply(Yai b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YhHW input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
Qed.
End QcYL.

Module QcsY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Import QNy QcDM QaTI Qah QeY Qei.
Import QeP QcYL Q5s Qaz QdP.
Definition YjwN {F}(start:state 64 F)
(obligation:state 64 F ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->Prop):=forall block b site caller args pl arr mark n(bo bs:word 64),
reached QG.entry_call start Yjd block ->lreach Yjd block site caller ->
YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error YZl 2 ->
reached Yjd block YaW b ->lreach YaW b site caller ->Ya b(strlit "pl")pl ->
FLOOKUP(globals caller)YU0=Some(ValWord arr) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YaG(w2n bo+88)(globals b) ->
w2n(pl+n2w 56)%w+8<=w2n bs ->w2n bs+80<=w2n arr ->w2n(YE bs)+64<=w2n arr ->
w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->
holds(Yaaf pl arr mark n)(memory b) ->
obligation b bo bs pl arr mark n.
Definition YjwP {F}(start:state 64 F):=
YjwN start(fun b bo bs pl arr mark n=>
YlA YaW b(fun u=>holds(Yaaf pl arr mark n)(memory u))Yca2).
Theorem YjwO input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->YjwP start ->YbSD start.
Proof.
intros D start Sites Writers block b s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held.
destruct(YhRy input ctxt s0 k block site caller args pl arr D Sites At Path Here Pl Ptr)as(bs & Block & Before & After & Key).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yam _ _(proj1 QeY.block_pointer_after_init)Yjd block _ b(YN _ _ C _ _ At)eq_refl Reach)as(_ & Same).
assert(Bs:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by(now rewrite Same).
apply(YjsE input ctxt s0 k b s(w2n bo+88)bs(Yaaf pl arr mark n)D Sites(Yn _ _ _ _ _ _ At Reach)Floor).
- intros a Own;specialize(Below a Own);lia.
- exact Bs.
- pose proof(w2n_lt arr);lia.
- intros a[Eq|(j & J & [->| ->])].
+ change(a=(pl+n2w 56)%w)in Eq;subst a;left;lia.
+ right;rewrite(Yq arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
+ right;unfold YpN;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia.
- exact Cut.
- assert(Trace:lreach YaW b site caller)by(exact(YbtT _ _ _ _ _ _(YEt _ _ _ _ _ Cut)Rest)).
assert(Pb:Ya b(strlit "pl")pl).
{ unfold Ya in *;rewrite(YiQ(strlit "pl")YaW b site caller ltac:(vm_compute;reflexivity)Trace)in Pl;exact Pl. }
exact(Writers block b site caller args pl arr mark n bo bs At Path Here Which Reach Trace Pb Ptr Bo Bs Floor Before After Key Room Gap Held).
- exact Held.
Qed.
End QcsY.

Module QdrT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbO.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yy).

Import Qmb Qac QL8 QWl QKz.

Import QZ QUj QiK.
 
Lemma Yj6R {F}(s:state 64 F)bo arr pl rows n bs ws:
w2n pl+64<=w2n bo ->catalog s bo arr pl rows n bs ws ->
forall c,c=ws \/c=(pl+n2w 48)%w \/c=(pl+n2w 56)%w ->catalog s bo arr pl rows n bs c.
Proof.
intros Order C.
pose proof C as((_ & PlLow & Fit & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _).
assert(Word:forall off,16<=off<=56 ->catalog s bo arr pl rows n bs(pl+n2w off)%w).
{ intros off Bound;apply(YeTg s bo arr pl rows n bs ws _ C);
rewrite Yq by(pose proof(w2n_lt bo);lia);lia. }
intros c[-> | [-> | ->]];[exact C|apply Word;lia|apply Word;lia].
Qed.
End QdrT.

Module QaV6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import QaEw QfS QCp Qbx QT QU QQ QG Qad Qae QcV Qar Qaq QaL QaO.
Open Scope N_scope.
Import Qb9g Qcho QaDi QaT QY QaI QZ.
Import QaXN Qge Qck QaD.
Theorem YdB1 {F}(s t:state 64 F)w bo arr idx suffix stop hp next:
withdrawal_tables s bo arr idx w ->Yasp s w bo arr suffix stop ->
Yo s hp ->Yo t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
YwP s t hp(w_log w) ->Yasp t w bo arr suffix stop.
Proof.
intros St(Order & Low & Room & Rows & h & a & d & e & Ph & Top & Group)Hp Next Grow D B Frame.
unfold Yo in Ph;rewrite Hp in Ph;injection Ph as <-.
destruct St as(old & aa & dd & ee & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _).
assert(End:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Order|split;[exact Low|split;[exact Room|split]]].
- apply(YeQh s t w suffix stop Rows End D);intros b n cell[(-> & ->)|(-> & ->)] [L H];apply Frame;lia.
- exists next,a,d,e;split;[exact Next|split;[lia|]].
eapply(Ycoa s t hp next _ _ Group Grow D B);intros x Bound Away;apply(Frame x Bound).
apply(Away(w_log w)YH);left;unfold YVn,YaLP,journal_output_regions;auto 8.
Qed.
End QaV6.

Module Qb92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaXN QaV6 Qx8 Qayi Qav.
Theorem YlN5 {F}(s t:state 64 F)bo arr idx w dest key val ret suffix stop:
mapped s ->withdrawal_tables s bo arr idx w ->Yasp s w bo arr suffix stop ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yasp t w bo arr suffix stop.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YdB1 s en w bo arr idx suffix stop hp next State Passive H Hn(proj1 Span)D B Write)as Entry.
pose proof(Yhqb en fin bo arr idx w suffix stop dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(Yasp(Yl t)w bo arr suffix stop);rewrite Frame;exact Out.
Qed.
Lemma YlNh {F}(s t:state 64 F)bo arr idx w f key v addr val suffix stop:
mapped s ->withdrawal_tables s bo arr idx w ->Yasp s w bo arr suffix stop ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
Yasp t w bo arr suffix stop.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Yasp en w bo arr suffix stop)by(exact Pass).
change(Yasp z w bo arr suffix stop);destruct f;
first[exact(Yhqb en z bo arr idx w suffix stop _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(YlN5 en z bo arr idx w _ addr val rv suffix stop M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qb92.

Module QaWU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Import QRt.
Open Scope N_scope.
Import QaXN QA0 Qbe.
Import QF3 QbGa QbM.
Inductive withdrawal_layout_kind:Type:=
| PassiveLayout(suffix stop:word 64)
| ActiveLayout(payload rows count:word 64)(builder:builder_region)
| IndexedLayout(payload rows count buf:word 64).
Definition Yde0 {F} layout(s:state 64 F)w bo arr:=
match layout with
| PassiveLayout suffix stop=>Yasp s w bo arr suffix stop
| ActiveLayout pl rows n builder=>YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder
| IndexedLayout pl rows n buf=>YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YC6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf
end.
Lemma Yfm7 {F}(s t:state 64 F)pl rows n bo arr w builder:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Yde0(ActiveLayout pl rows n builder)s w bo arr ->
Yde0(ActiveLayout pl rows n builder)t w bo arr.
Proof.
intros M G D B Gr;apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite M,G|exact D|exact B].
Qed.

Lemma Yjaa {F}(s t:state 64 F)pl rows n bo arr w buf:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Yde0(IndexedLayout pl rows n buf)s w bo arr ->
Yde0(IndexedLayout pl rows n buf)t w bo arr.
Proof.
intros M G D B(Group & Index);split;[exact(Yfm7 s t pl rows n bo arr w(BuilderKeyBuffer buf)M G D B Group)|].
pose proof Group as(hp & old & fresh & H & A & Hi & _).
apply(YezG s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)hp hp buf Group H);
try assumption;try lia;try now rewrite G;try solve[intros;now rewrite M].
all: try solve[unfold Yo;rewrite G;exact H].
all: try solve[split;lia].
intros x _ _;exact(f_equal(fun m:word 64 -> _=>m x)M).
Qed.
End QaWU.

Module QcGh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qii QQ QG QN QT QbI QCp Qbm Qac QU Qar QaO.
Theorem Yd8z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret:
YaV s bs pl rows n bo arr tx log builder ->
List.In spec(if block then block_rows++[YaC]else tx_rows) ->record_key_size spec=20 ->
Yj s(if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder.
Proof.
intros Group In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(proj1(Yba7 s t bs pl rows n bo arr tx log builder block spec dest key value ret Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run)).
rewrite Width;exact(Yxd bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yhqd {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret:
withdrawal_tables s bo arr idx w ->
YaV s(w_bs w)pl rows n bo arr(w_ts w)log builder ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaV t(w_bs w)pl rows n bo arr(w_ts w)log builder.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest)Group Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yd8z s t _ _ _ _ _ _ _ _ _ true YaC _ key value ret Group
ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yd8z s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret Group
ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yd8z s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret Group
ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QcGh.

Module Qb3k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaXN QaV6 Qx8 Qayi Qav.
Import QbX QaWL QcGh.
Theorem YlNY {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YaV t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YbTp s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
pose proof(Yhqd en fin pl rows n bo arr idx w _ builder dest key val rv In Entry Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(YaV(Yl t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);rewrite Frame;exact Out.
Qed.
Lemma Yfi8 {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
YaV t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(YaV z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);destruct f;
first[exact(Yhqd en z pl rows n bo arr idx w _ builder _ addr val rv S PassEn D Lo End M eq_refl eq_refl eq_refl Body)|
exact(YlNY en z bo arr idx w _ addr val rv pl rows n builder M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qb3k.

Module QcYM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qii QQ QG QN QT QbI QCp Qbm Qac QU Qar QaO.
Import Qby7 QF3.
Theorem YeAa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret buf:
YaV s bs pl rows n bo arr tx log builder ->
YC6 s bs pl rows n bo arr tx log builder buf ->
List.In spec(if block then block_rows++[YaC]else tx_rows) ->record_key_size spec=20 ->
Yj s(if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YC6 t bs pl rows n bo arr tx log builder buf.
Proof.
intros Group Index In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(Yf8U s t bs pl rows n bo arr tx log builder block spec dest key value ret buf Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Index Run).
rewrite Width;exact(Yxd bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yf9W {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret buf:
withdrawal_tables s bo arr idx w ->
YaV s(w_bs w)pl rows n bo arr(w_ts w)log builder ->
YC6 s(w_bs w)pl rows n bo arr(w_ts w)log builder buf ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YC6 t(w_bs w)pl rows n bo arr(w_ts w)log builder buf.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest)Group Index Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(YeAa s t _ _ _ _ _ _ _ _ _ true YaC _ key value ret buf Group Index
ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(YeAa s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret buf Group Index
ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(YeAa s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret buf Group Index
ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QcYM.

Module QbC6.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Lemma YeCV {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next buf:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
YaV s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->
Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
Y0y s t ->memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YC6 s bs pl rows n bo arr tx log builder buf ->YC6 t bs pl rows n bo arr tx log builder buf.
Proof.
intros bs tx log(h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State H Ht Al Span Gl D B W Name Live;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log YH(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch).
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Gr':YdC t next owns(old++fresh)).
{ apply(Ycoa s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart';apply(W x Earlier).
apply(Apart' log YH);left;unfold Ybp;right;right;right;left;right;auto. }
assert(Bo:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in *;lia]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
intros h xs ys P B' T' G;unfold Yo in P;rewrite Ht in P;injection P as <-.
destruct(Ypk t next next bs tx _ _ old fresh xs ys _ _ Bo Tf Gr' B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Yfr s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros b len x Seg Cell;pose proof(Yc1 s hp r b len Ready Seg).
unfold YA in Cell;apply W;unfold log;lia.
Qed.
End QbC6.

Module Qb93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaXN QaV6 Qx8 Qayi Qav.
Import QbX QaWL QcGh.
Import QcYM QbC6 QbM QF3.
Theorem YlN0 {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder buf:
mapped s ->withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YC6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YC6 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M State Passive Index Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YbTp s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yae false)=FLOOKUP(globals s)(Yae false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(YeCV s en pl rows n bo arr idx w builder hp next buf Passive State H Hn Al Span Gl D B Write Name Index)as Indexed.
pose proof(Yf9W en fin pl rows n bo arr idx w _ builder dest key val rv buf In Entry Indexed Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(YC6(Yl t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);rewrite Frame;exact Out.
Qed.
Lemma YlNe {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder buf:
mapped s ->withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YC6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
YC6 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M W Pass Index Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(YC6 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);destruct f;
first[exact(Yf9W en z pl rows n bo arr idx w _ builder _ addr val rv buf S PassEn Index D Lo End M eq_refl eq_refl eq_refl Body)|
exact(YlN0 en z bo arr idx w _ addr val rv pl rows n builder buf M S PassEn Index D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qb93.

Module QY1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QaXN Qb92 QaV6.
Import QaWU.
Import Qb3k QaWL QbX.
Import Qb93 Qas.
Section PassiveCommit.
Variable layout : withdrawal_layout_kind.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w /\Yde0 layout s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof. intros E S;destruct layout;change(withdrawal_complete_tables_layout(Yl t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@YaNo F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St & Pass);split;[exact(Y9B bo arr idx w s t Mem G D B St)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf].
3:{ exact(Yjaa s t pl rows n bo arr w buf Mem G D B Pass). }
2:{ exact(Yfm7 s t pl rows n bo arr w builder Mem G D B Pass). }
destruct St as(hp & a & d & e & H & Rest);assert(Ht:Yo t hp)by(unfold Yo;now rewrite G).
eapply(YdB1 s t w bo arr idx suffix stop hp hp);[exists hp,a,d,e;exact(conj H Rest)|exact Pass|exact H|exact Ht|lia|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W & P)L H K V Run;split;[exact(YbmF s t bo arr idx w f key v addr val M W L H K V Run)|
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(YlNh s t bo arr idx w f key v addr val suffix stop M W P L H K V Run)|exact(Yfi8 s t bo arr idx w f key v addr val pl rows n builder M W P L H K V Run)|split;[exact(Yfi8 s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)M W(proj1 P)L H K V Run)|exact(YlNe s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)buf M W(proj1 P)(proj2 P)L H K V Run)]]].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaB(YC3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u & Call & End).
apply(complete_tables_at_frame_layout u t _ _ _ _(Yjk _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Y9z s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YQn s t ret M(YbSF _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaB(Yyz(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(YaEY s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Clear);exact A).
destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z & SetIt & End).
apply(complete_tables_at_frame_layout z t _ _ _ _(Yjk _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YP _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YP _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(Yjk _ _ _ _ End)).
destruct(YpI _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(YaEY b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.

Definition YcFB(suffix stop:word 64) {F:Type} := @withdrawal_complete_tables_layout(PassiveLayout suffix stop)F.
End QY1.

Module Qb3l.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Import Qem Qac2 QhA QeU QdU QSj Qc4 QgC QasK QQ.
Import Parameters.

Theorem YdeV {F}(s t:state 64 F)pl rows n bo arr idx w hp next buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_tables s bo arr idx w ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t next ->w2n hp<=w2n next<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
w2n log+YH<=floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M(h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State(h0 & parts & records & zones & Dir & Snap & Live & Floor & Bound & Regions)H Ht Span D B W Name Accounts Limit.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1 Dir)as Ph0;unfold Yo in Ph0;rewrite H in Ph0;injection Ph0 as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log YH(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch & Protected).
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YH).
{ left;unfold Ybp;right;right;right;left;right;auto. }
assert(Bo:Yne s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]. }
assert(Tf:Yne s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;unfold tx,log in *;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q & Frame).
pose proof(Yc1 s hp q base len Q Seg)as(_ & LimitQ).
pose proof(Frame log YH base len Journal Seg)as Out.
unfold YA in Cell;unfold YS in Out;apply W;lia. }
destruct(Ybaj s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)
as(Bt' & Tt' & After).
exists next,parts,records,zones;split.
- exact(Yegt s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+ exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs & ys & X & Y & Old & Separated).
destruct(Ypk s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+ split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yo in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as <-.
destruct(Ypk t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Yfr s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Yc1 s hp r base len Ready Seg).
unfold YA in Cell;apply W;unfold log;lia.
Qed.
End Qb3l.

Module QdrU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qii QQ QG QN QT QbI QCp Qbm Qac QU Qar QaO.
Import Qby7 QF3.
Import QBv Qem Qaz.
Theorem YegL {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)spec dest key value ret:
let builder:=BuilderKeyBuffer buf in
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In spec(if block then block_rows++[YaC]else tx_rows) ->record_key_size spec=20 ->
Yj s(if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder Group Catalog Cell Buf Code In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(YhpT s t bs pl rows n bo arr tx log buf cell directory floor block spec dest key value ret Group Catalog Cell Buf Code
In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run).
intros h xs ys B Y Gr a Q;rewrite Width in Q.
destruct(Yxd bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)a Q)
as(b & len & R & C);exists b,len;auto.
Qed.

Corollary YfAV {F}(s t:state 64 F)pl rows n bo arr idx w buf cell directory floor dest key value ret:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
withdrawal_tables s bo arr idx w ->
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->
mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest)Group Catalog Cell Buf Code Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(YegL s t bs pl rows n bo arr tx log buf cell directory floor true YaC _ key value ret Group Catalog Cell Buf Code
ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(YegL s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 8 20 24 32)_ key value ret Group Catalog Cell Buf Code
ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(YegL s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 16 20 24 32)_ key value ret Group Catalog Cell Buf Code
ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QdrU.

Module QcGi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaXN QaV6 Qx8 Qayi Qav.
Import QbX QaWL QcGh.
Import QcYM QbC6 QbM QF3.
Import Qem Qb3l QdrU Qaz Qas.
Theorem YlNZ {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n log+YH<=floor ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M State Group Catalog Cell Buf Code Floor Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YbTp s en pl rows n bo arr idx w builder hp next Group State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yae false)=FLOOKUP(globals s)(Yae false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(YdeV s en pl rows n bo arr idx w hp next buf cell directory floor
M Group State Catalog H Hn Span D B Write Name Accounts Floor)as Current.
apply(withdrawal_scan_catalog_frame fin t bs pl rows n bo arr tx log buf cell directory floor Frame).
exact(YfAV en fin pl rows n bo arr idx w buf cell directory floor dest key val rv
In Entry Current Cell Buf Code Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call).
Qed.

Lemma YlNc {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n log+YH<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n bs ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M W Pass Catalog Cell Buf Code Floor Lo End K V Run.
pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:YaV en bs pl rows n bo arr tx log builder)by(exact Pass).
assert(Cat:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor).
{ exact(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor eq_refl Catalog). }
apply(withdrawal_scan_catalog_frame z(set_locals(locals s)z)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
destruct f;first[exact(YfAV en z pl rows n bo arr idx w buf cell directory floor _ addr val rv
S PassEn Cat Cell Buf Code D Lo End M eq_refl eq_refl eq_refl Body)|
exact(YlNZ en z bo arr idx w _ addr val rv pl rows n buf cell directory floor
M S PassEn Cat Cell Buf Code Floor D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QcGi.

Module QZT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QaXN Qb92 QaV6.
Import QaWU.
Import Qb3k QaWL QbX.
Import Qb93.
Import QcGi Qb3l Qem QY1 Qaz Qas.

Definition Y9A {F}(s:state 64 F)bo arr idx w pl rows n buf cell directory floor:=
withdrawal_complete_tables_layout(IndexedLayout pl rows n buf)s bo arr idx w /\
withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.

Section CatalogCommit.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YH<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
Y9A s bo arr idx w pl rows n buf cell directory floor.

Lemma Y2R {F}(s t:state 64 F):Yl t=Yl s ->catalog_complete s ->catalog_complete t.
Proof.
intros Frame(Tables & Catalog);split.
- exact(complete_tables_at_frame_layout(IndexedLayout pl rows n buf)s t bo arr idx w Frame Tables).
- exact(withdrawal_scan_catalog_frame s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor Frame Catalog).
Qed.

Lemma Yegr {F}(s t:state 64 F):
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_complete s ->catalog_complete t.
Proof.
intros M Mem G D B(Tables & Catalog);split.
- exact(complete_tables_same_layout(IndexedLayout pl rows n buf)bo arr idx w s t Mem G D B Tables).
- pose proof(proj1 Tables)as(hp & a & d & e & H & _ & High & _).
refine(YdeV s t pl rows n bo arr idx w hp hp buf cell directory floor
M(proj1(proj2 Tables)) (proj1 Tables)Catalog H
ltac:(unfold Yo;rewrite G;exact H)ltac:(lia)D B _ ltac:(now rewrite G)ltac:(now rewrite G)JournalFloor).
unfold YwP;intros x _ _;exact(f_equal(fun data=>data x)Mem).
Qed.

Lemma YfAq {F}(s t:state 64 F)f key v addr val:
mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
catalog_complete t.
Proof.
intros M(Tables & Catalog)Lo Hi K V Run;split.
- exact(write_complete_return_layout(IndexedLayout pl rows n buf)s t bo arr idx w f key v addr val M Tables Lo Hi K V Run).
- exact(YlNc s t bo arr idx w f key v addr val pl rows n buf cell directory floor
M(proj1 Tables)(proj1(proj2 Tables))Catalog CellFit BufFit CodeFit JournalFloor Lo Hi K V Run).
Qed.

Lemma YhW0 {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(YaB(YC3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u & Call & End).
apply(Y2R u t(Yjk _ _ _ _ End));exact(YfAq s u TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma YfAQ {F}(s t:state 64 F)addr val e1 e2:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(Y9z s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(Y2R fin t Exit(YhW0 en fin addr val rv Me(Y2R s en Entry W)Lo Hi K Va E)).
Qed.
Lemma YhWi {F}(s t:state 64 F)ret:mapped s ->catalog_complete s ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Run;pose proof(YQn s t ret M(YbSF _ _ _ _ _(proj1(proj1 S)))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(Yegr s t M Mem Gl D B S).
Qed.
Lemma YhWa {F}(s t:state 64 F)addr ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A Run.
destruct(YaB(Yyz(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(YaEY s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(Y2R fin u Exit(YhWi en fin v Me(Y2R s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Clear);exact A).
destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z & SetIt & End).
apply(Y2R z t(Yjk _ _ _ _ End));exact(YfAQ u z addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YP _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem YhWx {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A V Run;destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(YfAQ s u addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YP _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:catalog_complete b)by(exact(Yegr u b Mu Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q b last ret eq_refl Tail)as(z & Test & End)end.
eapply(Y2R z);[exact(Yjk _ _ _ _ End)|].
destruct(YpI _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(YaEY b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(Y2R fin z Exit(YhWa en fin addr v0 Me(Y2R b en Entry Up)Lo Hi Addr E)).
Qed.

End CatalogCommit.
End QZT.

Module QcsZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import QoD QCd.
Import QbXe QF3 QbC6 QbM.
Example empty_keeps_index: forallb(Qah.entry_ok(Yae false)empty_account_family)(functions guestAst)=true /\keeps_key(Yae false)empty_account_family YfY=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaWL QbX.
Theorem YhpV {F}(start s t:state 64 F)bo arr idx w pl rows n builder buf:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YC6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->evaluate(YfY,s)=(None,t) ->YC6 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M Base Site St Group Index Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:Yf4 s).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(YfY,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other & Pn & Size & Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YeCV s t pl rows n bo arr idx w builder hp next buf Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(Yavp s t hp Ms Hp Hi Run);lia.
- exact(Yao _ _(proj1 empty_keeps_index) (YfY,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
Qed.
End QcsZ.

Module Qcs0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yq1)(functions guestAst)&&keeps_key k Yq1 after_block_read)Yv2=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Import QaXN.
Theorem YlOJ input ctxt s0 k en last bo arr idx w nib lower rv suffix stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->Yasp en w bo arr suffix stop ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yasp last w bo arr suffix stop.
Proof.
intros D start At St(Slo & BaseLow & Room & Rows & h & aa & dd & ee & P0 & Top & Group)Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
unfold Yo in P0;rewrite Hp in P0;injection P0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(FitTx:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Slo|split;[exact BaseLow|split;[exact Room|split]]].
- apply(YeQh en last w suffix stop Rows FitTx Dom);intros b n cell[(-> & ->)|(-> & ->)] [L Hx];apply Old;lia.
- exists next,aa,dd,ee;split;[exact H|split;[lia|]].
apply(YwA en last hp next _ _ Group(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Yc1 en hp row b n(proj1(proj1 Group row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yv YlX]in L;lia.
Qed.
End Qcs0.

Module QdrV.
Import QAn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import Qjx QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QY1 Qcs0.
Import QaWU.
Import Qnn.
Section Lift.
Variable layout : withdrawal_layout_kind.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaB(YC3 BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply((complete_tables_at_frame_layout layout)u t _ _ _ _(Yjk _ _ _ _ End));exact((write_complete_return_layout layout)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout layout)en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout layout)last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof((write_complete_return_layout layout)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact((complete_tables_at_frame_layout layout)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout layout)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout layout)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact((complete_tables_at_frame_layout layout)z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout layout)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout layout)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout layout)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
destruct(YDr input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof(proj1 W)as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
split;[exact(Yde4 input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YF<=w2n(w_bs w))by(destruct(proj1 W)as(h & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floor & _);exact Floor).
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(YlOJ input ctxt s0 k en last bo arr idx w nib lower v suffix stop D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W)Order Nib Above U P End ltac:(lia))| |].
- apply(Yazp input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder nib v D(Yn _ _ _ _ _ _ Out Visit)Nib Above U P(proj2 W));[exact Floor'|exact End|lia].
- split.
+ apply(Yazp input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D(Yn _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W)));[exact Floor'|exact End|lia].
+ apply(YhpY input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D(Yn _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W))(proj2(proj2 W)));[exact Floor'|exact End|lia].
Qed.
End Lift.
End QdrV.

Module QcGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import QoD QCd.
Import QaXN QaV6.
Theorem YlNH {F}(start s t:state 64 F)bo arr idx w suffix stop:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
withdrawal_tables s bo arr idx w ->Yasp s w bo arr suffix stop ->evaluate(YfY,s)=(None,t) ->Yasp t w bo arr suffix stop.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:Yf4 s).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(YfY,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other & Pn & Size & Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YdB1 s t w bo arr idx suffix stop hp next St Pass Hp Pt Size Dom Byte).
intros x Old _;apply(Yavp s t hp Ms Hp Hi Run);lia.
Qed.
End QcGj.

Module QbOw.
Import QcsZ Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import Qjx QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QdrV QBX QoD Qe4.
Import QcGj QY1.
Import QaWU.
Import QbXe.
Section Complete.
Variable layout : withdrawal_layout_kind.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Here((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
apply((complete_tables_at_frame_layout layout)mid t _ _ _ _(eq_trans Exit(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached Yaq out YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(YdeW start b mid bo arr idx w M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)Call)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(YlNH start b mid bo arr idx w suffix stop M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|exact(Yfji start b mid bo arr idx w pl rows n builder M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|split;[exact(Yfji start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))Call)|exact(YhpV start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))(proj2(proj2 B))Call)]].
Qed.
End Complete.
End QbOw.

Module QbSZ.
Import QbC6 Qas QbM.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Section Complete.
Variable layout : withdrawal_layout_kind.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout layout s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
Y0y s t ->memaddrs t=memaddrs s ->be t=be s ->YwP s t hp(w_log w) ->
(match layout with IndexedLayout _ _ _ _=>FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false)|_=>True end) ->
withdrawal_complete_tables_layout layout t bo arr idx w.
Proof.
intros(St & Pass)H N A Span Gl D B W Name;split;[exact(Yah8 s t bo arr idx w hp next St H N A Span Gl D B W)|
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(YdB1 s t w bo arr idx suffix stop hp next St Pass H N(proj1 Span)D B W)|exact(YbTp s t pl rows n bo arr idx w builder hp next Pass St H N A Span Gl D B W)|split;[exact(YbTp s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next(proj1 Pass)St H N A Span Gl D B W)|exact(YeCV s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next buf(proj1 Pass)St H N A Span Gl D B W Name(proj2 Pass))]]].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Yab7,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yab7 b)in Next.

assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp & Ya2q & read_arrays & write_arrays & H & Al & Hi & _).
destruct(YaB YW4 YUa b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YaVz b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached Yaq out YUa u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(YQ1 _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywb st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached Yaq out Ywb mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(YbpA st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)StoreRun)as(Gm & Keep).
assert(Fm:YaN7 b mid hp(Yaa hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yaa hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- destruct layout;try exact Logic.I;rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(YcW b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybi _ _ _ _ StoreRun))as Lmid.
destruct(YaB(Yyz(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Y9z mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout layout)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Yjk _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout layout)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout layout)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End QbSZ.

Module QaGZ.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import Ast.
Import Parameters.
Import QT QN Qg1 QZ QQf.
Open Scope N_scope.
Definition withdrawal_row_address rows j:=(Ygh rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,Ygh;rewrite Yq by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=Yyz(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Definition withdrawal_iteration:=match Yh guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
End QaGZ.

Module QZ5.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbSZ QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Variable layout : withdrawal_layout_kind.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change((withdrawal_complete_tables_layout layout)z bo arr idx w);exact((output_withdrawal_credit_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout layout)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 S)as(hp & a & d & e & H & Al & Hi & _).
apply((complete_tables_across_journal_layout layout)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
- destruct layout;try exact Logic.I;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YxH _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(YxH _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?YM0)=_=>set(b:=YM0)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Yb4y _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(Ya3 _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:Ya en(strlit "w")(Ygh rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout layout)last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout layout)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.







Definition YcFD(suffix stop:word 64) := @withdrawal_loop_complete_layout(PassiveLayout suffix stop).
End QZ5.

Module Q08.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Import Qbeo QbSn Qil QaY Qd3.
Import QZM Qdf.
Import QhV.
Import QcW0.
Theorem Yhp0 input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->w2n nib+64<=w2n cell ->
forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Before Journal Below.
exact(YlN8 input ctxt s0 k out bo arr idx w rows n lower cell nib D Out Order Lo Size Cap U P Front(or_introl(conj Before Journal))Below).
Qed.
End Q08.

Module Q0C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaDi QjW Qck QaD Qfy QYX QaO QaT QdD Qbx QdR Q34 QaI QY Qa4 Qar Qe0 QaG Qand Qae QaL Qan.
Open Scope N_scope.
Import QcWR QCp Qc1 QG QQ QN QJ Qai Q4H QaFP Qad QaN QjX Qby.
Import QaXN Qcho Qba QeH Qah QfS ProtectedGlobal QU Qaf.
Theorem YaVD {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YEB s bo arr idx ->
exists w suffix stop,withdrawal_tables t bo arr idx w /\Yasp t w bo arr suffix stop.
Proof.
intros M B At U P Cut Run S;destruct(YiSN start s t lower bo arr idx M B At U P Cut Run S)as(w & State).
destruct(Yjeq start s t lower bo arr idx M B At U P Cut Run S)
as(stop & buf & log & bs & bt & ts & Sk0 & J0 & Bs & Bt & Ts & Hp & rd & wr & storage & a & d & e & Rd & Wr & St & Lr & Lw & Ls & End & suffix & Low & High & Rows & Group).
exists w,suffix,stop;split;[exact State|].
destruct State as(old & aa & dd & ee & H & Al & Fit & Sk & J & Cap & Bs' & Ts' & _ & _ & _ & _ & _ & Floor & Gap & Gap2 & _ & _ & _ & _ & _ & Bt' & Rd' & Wr' & St' & _).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Skeep:FLOOKUP(globals t)sk_key=FLOOKUP(globals s)sk_key).
{ pose proof initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _).
exact(Yao _ _ Closed(_,s)C(eq_refl:keeps_key sk_key Ydm Qc1.fresh_tx_call=true)_ _ Run). }
destruct journal_globals_fixed as[(_ & Fixed)_].
pose proof(Yao _ _ Fixed(_,s)C(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ Run)as Jkeep.
change(FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))in Jkeep.
rewrite Skeep,Sk0 in Sk;injection Sk as EQ;subst buf;rewrite Jkeep,J0 in J;injection J as EQ;subst log.
rewrite Bs' in Bs;injection Bs as EQ;subst bs;rewrite Ts' in Ts;injection Ts as EQ;subst ts.
destruct Bt as(_ & BT);rewrite(proj2 Bt')in BT;injection BT as EQ;subst bt.
destruct Rd as(_ & RD);rewrite(proj2 Rd')in RD;injection RD as EQ;subst rd.
destruct Wr as(_ & WR);rewrite(proj2 Wr')in WR;injection WR as EQ;subst wr.
destruct St as(_ & ST);rewrite(proj2 St')in ST;injection ST as EQ;subst storage.
change(w2n YF)with 2701132496 in Floor.
split;[lia|split;[lia|split;[lia|split;[exact Rows|exists stop,a,d,e;split;[exact Hp|split;[lia|exact Group]]]]]].
Qed.
End Q0C.

Module QdrW.
Import QAn Qas QbX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import Qjx QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QY1 Qcs0.
Import QaWU.
Import Qnn.

Import QZT Qrc QqY QdU QdJ Qem Qc4 Qas QWZ Qaz.
Section CatalogReads.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YH<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
Y9A s bo arr idx w pl rows n buf cell directory floor.
Local Abbreviation AtFrame := (Y2R bo arr idx w pl rows n buf cell directory floor).
Local Abbreviation Write := (YfAq bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor).

Lemma YhWT {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Run;destruct(YaB(YC3 BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(AtFrame u t(Yjk _ _ _ _ End));exact(Write s u BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem YhWE {F}(s t:state 64 F)addr rv:
mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_complete en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_complete last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(Write s u TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(Write m z TransactionRead keyexp one addr(n2w 1)Mm(AtFrame u m Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(YhWT en f addr r Me(AtFrame z en Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.

Theorem YjYC input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo -> w2n(w_bs w)<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site St Order CatalogFloor Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YhWE s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here(Tables & Catalog)End Ct;pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(bs & nib & B & Nib & Above).
pose proof(proj1 Tables)as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
assert(Front:w2n YF<=w2n(w_bs w)).
{ destruct(proj1 Tables)as(h & aa & dd & ee & H0 & A0 & Max & K0 & J0 & Cap0 & B0 & T0 &
Low & KeyEnd & LogEnd & OutEnd & TxEnd & StartFloor & _);exact StartFloor. }
assert(Group:YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf))by(exact(proj1(proj2 Tables))).
assert(Ct':lower<=clock last)by(lia).
split.
- split.
+ exact(Yde4 input ctxt s0 k en last bo arr idx w nib lower v D Visit(proj1 Tables)Order Nib Above U P End Ct').
+ split.
* exact(Yazp input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v D Visit Nib Above U P Group Front End Ct').
* exact(YhpY input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v buf D Visit Nib Above U P Group(proj2(proj2 Tables))Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,Yea en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YaMO input ctxt s0 k en last lower h0 directory parts records zones(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YaTM input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End CatalogReads.
End QdrW.

Module QdrX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import QoD QCd QBX.
Import QbXe QF3 QbC6 QbM.
Example empty_keeps_index: forallb(Qah.entry_ok(Yae false)empty_account_family)(functions guestAst)=true /\keeps_key(Yae false)empty_account_family YfY=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaWL QbX.

Import Qb3l Qem Qas QdrW QZT QcsZ Qaz QbR Qaj Qe4.
Example empty_keeps_catalog:
forallb(Qah.entry_ok(strlit "bal_accounts")empty_account_family)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")empty_account_family YfY=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YlNE {F}(start s t:state 64 F)bo arr idx w pl rows n buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n(w_log w)+YH<=floor ->evaluate(YfY,s)=(None,t) ->
withdrawal_scan_catalog t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Proof.
intros builder M Base Site St Group Catalog FloorBound Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:Yf4 s).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(YfY,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other & Pn & Size & Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YdeV s t pl rows n bo arr idx w hp next buf cell directory floor
Ms Group St Catalog Hp Pt(conj Size Bound)Dom Byte _ _ _ FloorBound).
- intros x Old _;apply(Yavp s t hp Ms Hp Hi Run);lia.
- exact(Yao _ _(proj1 empty_keeps_index) (YfY,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
- exact(Yao _ _(proj1 empty_keeps_catalog) (YfY,s)(proj1 Ms)(proj2 empty_keeps_catalog)_ _ Run).
Qed.

Theorem YjYx input ctxt s0 k out s t bo arr idx w addr lower rv
pl rows n buf cell directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
Y9A s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->
w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YE(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YH<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y9A t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site W Order Floor CellFit BufFit CodeFit JournalFloor Lo Hi A U P Run Time.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C.
pose proof(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as Dom.
assert(M:mapped start).
{ unfold mapped;split;[exact C|exact Dom]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Y9A z bo arr idx w pl rows n buf cell directory floor).
{ apply(YjYC bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
input ctxt s0 k out en z addr lower v D Out Here(Y2R bo arr idx w pl rows n buf cell directory floor s en eq_refl W)
Order Floor Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(Y2R bo arr idx w pl rows n buf cell directory floor z b eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
apply(Y2R bo arr idx w pl rows n buf cell directory floor mid t(eq_trans Exit(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached Yaq out YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as FromStart.
split.
- split;[exact(YdeW start b mid bo arr idx w M(Yad _ _ _ D)FromStart(proj1(proj1 B))Call)|].
split.
+ exact(Yfji start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yad _ _ _ D)
FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))Call).
+ exact(YhpV start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yad _ _ _ D)
FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2(proj2(proj1 B)))Call).
- exact(YlNE start b mid bo arr idx w pl rows n buf cell directory floor M(Yad _ _ _ D)FromStart
(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2 B)JournalFloor Call).
Qed.
End QdrX.

Module QcGk.
Import QbC6 Qas QbM.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QZT QdrX Qb3l Qaz QaD QbSZ.
Theorem YjYA input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
Y9A s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->
w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YE(w_bs w))+52<=w2n(w_ts w) ->
w2n(w_log w)+YH<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y9A t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site Input Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey Akey U P Run Cut.
set(Complete:=fun x:state 64 HostMemory.HostMemory=>Y9A x bo arr idx w pl rows n buf cell directory floor)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Yab7,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yab7 b)in Next.

lazymatch type of Look with evaluate(_,?st0)=_=>set(account_entry:=st0)in * end.
assert(Zs:Complete z).
{ apply(YjYx input ctxt s0 k out account_entry z bo arr idx w addr lower ret pl rows n buf cell directory floor D Out Enter
(Y2R bo arr idx w pl rows n buf cell directory floor s account_entry eq_refl Input)
Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(Y2R bo arr idx w pl rows n buf cell directory floor z b eq_refl Zs)as State.
pose proof(proj1(proj1 State))as(hp & Ya2q & read_arrays & write_arrays & H & Al & Hi & _).
destruct(YaB YW4 YUa b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YaVz b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached Yaq out YUa u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(YQ1 _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywb st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached Yaq out Ywb mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(YbpA st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)StoreRun)as(Gm & Keep).
assert(Fm:YaN7 b mid hp(Yaa hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:Complete mid).
{ destruct Fm as(G & Old).
assert(Ptr:Yo mid(Yaa hp(n2w 56)))by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Align:aligned 3(Yaa hp(n2w 56)))by(unfold Yaa;apply aligned_align).
assert(Span:w2n hp<=w2n(Yaa hp(n2w 56))<=w2n Yy)by(lia).
assert(Gl:Y0y b mid).
{ intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity]. }
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Framed:YwP b mid hp(w_log w))by(intros x Before _;exact(Old x Before)).
assert(Key:FLOOKUP(globals mid)(Yae false)=FLOOKUP(globals b)(Yae false))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals b)(strlit "bal_accounts"))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
split.
- exact(complete_tables_across_journal_layout(IndexedLayout pl rows n buf)b mid bo arr idx w hp(Yaa hp(n2w 56))
(proj1 State)H Ptr Align Span Gl Dom Byte Framed Key).
- exact(YdeV b mid pl rows n bo arr idx w hp(Yaa hp(n2w 56))
buf cell directory floor Mb(proj1(proj2(proj1 State))) (proj1(proj1 State))(proj2 State)H Ptr Span Dom Byte Framed Key Accounts JournalFloor). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(YcW b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybi _ _ _ _ StoreRun))as Lmid.
destruct(YaB(Yyz(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(after_commit & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Y9z mid after_commit(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact(Y2R bo arr idx w pl rows n buf cell directory floor f t
(eq_trans End(eq_trans Finish(eq_trans(Yjk _ _ _ _ R)Exit)))
(YhWx bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
en f addr hp v Me(Y2R bo arr idx w pl rows n buf cell directory floor mid en Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QcGk.

Module Q0D.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbSZ QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa QaD.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.

Import QZT QcGk Qb3l Qem QZ5 Qaz Qas QbM.
Section CatalogCreditRows.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl input_rows Ybyf buf cell directory:word64)(floor:N).
Hypothesis BlockFloor:w2n(w_bs w)<=floor.
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YH<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
Y9A s bo arr idx w pl input_rows Ybyf buf cell directory floor.
Local Abbreviation AtFrame := (Y2R bo arr idx w pl input_rows Ybyf buf cell directory floor).
Theorem YhwW input ctxt s0 k out s t rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
apply(AtFrame z(set_locals(locals s)z)eq_refl).
exact(YjYA input ctxt s0 k out en z bo arr idx w addr lower v pl input_rows Ybyf buf cell directory floor
D Out Path(AtFrame s en eq_refl State)Order BlockFloor CellFit BufFit CodeFit JournalFloor Begin End eq_refl U P Body Time).
Qed.

Lemma YlNa {F}(s t:state 64 F):
mapped s ->catalog_complete s ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables & Catalog)Run;split.
- exact(withdraw_reset_complete_layout(IndexedLayout pl input_rows Ybyf buf)s t bo arr idx w Tables Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 Tables)as(hp & a & d & e & H & Al & Hi & _).
refine(YdeV s(set_global(strlit "journal_n")(ValWord(n2w 0))s)pl input_rows Ybyf bo arr idx w hp hp buf cell directory floor
M(proj1(proj2 Tables))(proj1 Tables)Catalog H _ ltac:(lia)eq_refl eq_refl _ _ _ JournalFloor).
+ unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
+ intros x Old Outside;reflexivity.
+ cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
+ cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YlNU input ctxt s0 k out s t rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YxH _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(YxH _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?YM0)=_=>set(b:=YM0)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Yb4y _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(Ya3 _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:Ya en(strlit "w")(Ygh rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:catalog_complete en)by(exact(Yegr bo arr idx w pl input_rows Ybyf buf cell directory floor CellFit BufFit CodeFit JournalFloor
b en Mb Mem G Dom Byte(AtFrame s b eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(YhwW input ctxt s0 k out en mid rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(YP _ _ _ _ Credit(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out At)))as Mm.
pose proof(YlNa mid after Mm Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
eapply AtFrame;[exact Exit|exact(AtFrame after last F Cl)].
Qed.
Theorem YcdR input ctxt s0 k out rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->
catalog_complete s ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(YlNU input ctxt s0 k out(dec_clock s)mid rows j n lower D Out Here(AtFrame s(dec_clock s)eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.

End CatalogCreditRows.
End Q0D.

Module Q09.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY.
Import QaB.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc1.
Import QjX.
Import QKt.
Import QeH.
Import QF3.
Import QrZ.
Import QhA.
Import QCp.
Import QQf.
Import Qdf.

Import QZM.
Import QqA.
Import QTb.
Import Q0C.

Import QMv.
Import Qsf Q0e.
Import QbGd QZk QZT Q0D.
Import QQH Qbk Qba QWJ Qew.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).

 



Example withdrawal_key_checks:Ye0 Yd6 YbzY YLF YiW=false /\
keeps_key sk_key Ydm YiW=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



 
End Q09.

Module Q0E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QCf QUs QWS QKU.
Import QV1 QFv Qem Qd2 QgC Qc4 QeU QhA Qas QaB.
Theorem YhWd {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial(YLO off)s ->
List.In off[24;8;40;16;48] ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YLO off,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(YaIu off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
destruct(YcTX initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybp;right;right;right;right;right;auto).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycr parts records zones b n ->Ycr more records zones b n).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YPY in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).
Lemma YbVD {F}(initial s t:state 64 F)
bs pl rows n bo arr tx log builder(cell:word 64)off:
mapped initial ->reached QG.entry_call initial(YLO off)s ->
List.In off[24;8;40;16;48] ->
YaV s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YLO off,s)=(None,t) ->
Yo5 s ->Yo5 t.
Proof.
intros M At In G Front Prior Run(ts & storage & Ts & Slot & Zero).
pose proof G as(h & os & fs & _ & _ & _ & _ & _ & _ & Tx & _).
assert(Eq:ts=tx).
{ change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Ts in Tx;now injection Tx. }
subst ts.
destruct(Yfnn initial s t bs pl rows n bo arr tx log builder cell storage off M
At In G Front Prior Slot Zero Run)as(Next & Ptr & Count & _).
pose proof Next as(h' & os' & fs' & _ & _ & _ & _ & _ & _ & Tnext & _).
exists tx,storage;exact(conj Tnext(conj Ptr Count)).
Qed.

Theorem YhWc {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial YhC s ->
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YhC,s)=(Some(panSem.Return rv),t) ->
exists mid,reached YhC s YQN mid /\
evaluate(YQN,mid)=(Some(panSem.Return rv),t) /\
YaV mid bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(Yo5 s ->Yo5 mid).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached YhC s YhC s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Yo5 s ->Yo5 s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaB p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached YhC s(YLO off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(YhWd initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New & Layout & K);
assert(E:Yo5 s ->Yo5 mid)by(
intro Begin;exact(YbVD initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhC s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End Q0E.

Module QOJ.
Import Qaz.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbJ QU Qcg.
Import Parameters.
Import QG QQ.
Import Qaa Qad.
Import SourceSemantics.
Import Qab Qaj QaO QaI.
Import lemmas.
Import Qau QY Qan.
Import Qac.
Import Qar.
Import QaT.
Import alignment.
Import Qbm QbX.
Import extra.
Import option.
Import Qem Qas.
Import asm.
Import list.
Import alist.
Import Qcs.
Import ffi.
Import QKt.
Import QiW.
Import Qc4 QdU.
Import Qcb QbW.
Import QeU QhA.
Import QCp.
Import Qew.
Import QLU.
Import QWb QV9.
Import QC4 QhO.
Import Q0z QT3 Qei Q0p QAO QzP QKU.
Import Qtn QZA Q0A QSj Q0B QNs QgC.


Import Qem Q0E QWS.
Import QdF.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).

 
Theorem YlOe input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Ybk,en)=(None,fin) ->lower<=clock fin ->
YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
YvD en(w_ts w)pins ->
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YF<=floor ->
YaV fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YF)with 2701132496 in Floor;lia).
destruct(Y14 en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YbSB b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(Ybg en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yaj b tx 16(Yv item))by(change(Yaj(Yl b)tx 16(Yv item));rewrite B0;exact Slot).
assert(Peer:YRt en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y62 en bo arr idx w W
(YMi input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=YE bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YaV y bs pl rows n bo arr tx log builder /\YvD y tx pins /\
YRt y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YEH YbG b Q Ydw).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(Ya2M b x tx(Yv item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YKw Ydw x Q Cx(fun _=>false)account_scan_writer(YbBJ _ x Q Cx _)ltac:(intros q X;discriminate X)Ydw ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu & Pu & Present & Cell & Current).
unfold Yvy in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\YoA h parts records zones more rs zs /\
YcF result top directory more rs zs /\Yla result top bs pl rows n bo arr tx log builder more rs zs /\
YaV result bs pl rows n bo arr tx log builder /\
Yp3 result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,YD5 tx cell pins a ->memory result a=memory u a) /\YJ8 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMi input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(Ybcn u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(YbsL input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(Yaem u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YbLv input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YOM map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)Ysj).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[Ysj List.In];tauto. }
refine(YbVB start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yad _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YaSW start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yv q=Yv item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yv item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Yazx x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya6 x h0 h0 q item(YaO x h0 q Qready)
(YaO x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(YaQf u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(YauQ h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(Ya1o h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YaII YbG b Q outer_guard Ydw Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:Yo5 mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:YaV tail bs pl rows n bo arr tx log builder)
by(change(YaV(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Yo5 tail)by(change(Yo5(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(YhWc start tail z bs pl rows n bo arr tx log buf cell directory floor val
M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI).
pose proof(YbqY m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(YaV(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(YaV(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End QOJ.

Module Q1x.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU QaS Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc1.
Import QjX.
Import QKt.
Import QeH.
Import QF3.
Import QrZ.
Import QhA.
Import QCp.
Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).

Definition YgoC k:=if bool_decide(k=strlit "bal_key_buf" \/k=strlit "bo")then YgW else Ydm.
Example merge_catalog_key_checks:
forallb(fun k=>forallb(Qah.entry_ok k(YgoC k))(functions guestAst) &&keeps_key k(YgoC k)withdrawal_merge)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"]=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YjXL {F}(s t:state 64 F)bo arr idx:
YnG s bo(w2n arr+128)[(56,arr);(64,idx)] ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") ->
memaddrs t=memaddrs s ->(forall a,List.In a[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory t a=memory s a) ->
YaG(w2n arr+128)(globals t) ->YnG t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros(B & Gap & _ & Fs)Gb D Mem Al;split;[rewrite Gb;exact B|split;[exact Gap|split;[exact Al|]]].
intros off x In;destruct(Fs off x In)as(Le & Sa & Ga);split;[exact Le|split;[rewrite D;exact Sa|]].
unfold Yj in *;rewrite Mem;[exact Ga|].
destruct In as[E|[E|[]]];injection E as <- <-;cbn[List.In];tauto.
Qed.

 
End Q1x.

Module Q1Q.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.
Import Qc1.
Import QjX.
Import QKt.
Import QeH.
Import QF3.
Import QrZ.
Import QhA.
Import QCp.
Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).

Example merge_bs_check:forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\
keeps_key(strlit "bs")Ydm withdrawal_merge=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End Q1Q.

Module QcYN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qdw QfE Qao QcA Qcm Qcu Qaw QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Import QavM QhA Qby8 Qd2 QawL QasK QeU QgC Qc4 QjO Qaqp QavK QahT QavL QYj QatW Qaum QIu.
Import QSj.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QaM Qct QeM QeZ QcG Qde Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby.
Import Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qak.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8.
Import SourceSemantics.
Import Qaj QcS Qef QbI QdR Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau Qat Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5.
Import Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej.
Import Qaz Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import Qdk.
Import Qfp Qhy QbT.
Import QdV.
Import QfS.
Import Qii.
Import Qjx QfN QfW Qcs Qcp Qjk.
Import QjW Qbc.
Import Qf8.
Import QmA.
Import Qpv.
Import QaxS.
Import QZA Qby8.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Lemma YhW2 {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0:
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones b0 len0 ->
aligned 3 hp ->96<=w2n hp<=w2n Yy ->
Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
YvI s bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
Yaan s(Y4p(YA b0 len0)(memory s)).
Proof.
intros Dir Snapshot Prot Align Bound Addr AddrFit Key B Y Group.
pose proof Snapshot as(os & fs & O & Fs & Both & Sep).
destruct(Ypk s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
refine(Yclk s hp directory key segments(YJH records zones)_ bs pl rows n bo arr tx log builder os fs
(YbVA s hp directory segments records zones Dir)Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;exact(proj1(YaMP segments records zones b0 len0 a Prot A)).
- intros a A;exact(proj2(YaMP segments records zones b0 len0 a Prot A)).
Qed.

Theorem YlIq {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv b0 len0:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YaV u bs pl rows n bo arr tx log builder ->
YcF u hp directory segments records zones ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones b0 len0 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
forall a,YA b0 len0 a ->memory z a=memory u a.
Proof.
intros builder M Base Root Names Look Bsite At Run Group Dir Snapshot Prot Operand.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f YaME)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f QC4.YOM)by(cbn[QC4.YOM map List.In]in *;tauto).
pose proof(Ybm8 f vs cmd ls rt Full Vec Look)as Vbody.
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as <-;pose proof(proj1 Dir)as H.
assert(Bound:96<=w2n hp<=w2n Yy).
{ destruct Prot as((p & len & Seg & _) & _).
pose proof(proj1(proj2(proj2(proj2 Dir)))p len Seg)as(Lo & Wide & Top);lia. }
set(frame:=Y4p(YA b0 len0)(memory u)).
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(Ya1e en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1g en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(Ya1f en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1h en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
pose proof(YhW2 u hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0
Dir Snapshot Prot A Bound K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Yaan x frame)
by(intros x Here;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(Yahq false)x ->YaDI x frame)
by(intros x Here;apply Ybe3;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
intros a In.
refine(Ybqy start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run a In).
intros x Here;exact(Ybqx cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QcYN.

Module QcYO.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc.
Import panLang.
Import QlY QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QF3 QbGa QbNI QbNJ QA0.
Import Qpv QjG Qc4 QgC Qr1 QmA Qe4.
Import Q78 QaEy QeU.
Import QbCI QhA QbNK.
Import QSj Qb5 Qbn.

Import Qtn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).

 
Theorem YhWu {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=YE bs in mapped s ->YcF s hp tab segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
Ywc segments buf 52 ->Yaoh records zones buf 52 ->
w2n buf+52<=w2n bo ->w2n bo+72<=dimword 64 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top tab more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\YaV t bs pl rows n bo arr tx log builder /\
Yp3 t bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,YA bo 72 a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away BoAfter BoFit Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold Yo in H;rewrite P in H;injection H as <-.
refine(YchG s t hp tab segments records zones buf rv
(fun x stop more=>Yla x stop bs pl rows n bo arr tx log builder more records zones /\
YaV x bs pl rows n bo arr tx log builder /\
Yp3 x bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,YA bo 72 a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap & Gr & Ix & Retained & Earlier & Out).
assert(Keep:YdA x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(Ya2R x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(Y2C x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(YbPH x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
intros a I;rewrite(f_equal fst Data:memory y=memory x);exact(Out a I).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y2C s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(YbPH s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ya2R s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(YchF u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(YfAx u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
* split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- destruct(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
split.
2:{ intros a I.
assert(OutReg:Yda(Ybp bs pl rows n log bo arr builder tx)tx bo 72)
by(left;unfold Ybp;right;right;right;left;left;right;left;auto).
rewrite(Words _ _ a OutReg I);apply W;right;unfold YA in I;lia. }
intros a L E.
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold Ybp;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcYO.

Module QcYP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QCf QUs QWS QKU.
Import QV1 QFv Qem Qd2 QgC Qc4 QeU QhA Qas QaB.

Import Q0E.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).

 
Theorem YhWe {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial(YLO off)s ->
List.In off[24;8;40;16;48] ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YLO off,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell /\
(forall a,YA bo 72 a ->memory t a=memory s a).
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(YaIu off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
destruct(YcTX initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybp;right;right;right;right;right;auto).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycr parts records zones b n ->Ycr more records zones b n).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YPY in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- split.
+ change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
+ intros a I;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;apply(Words bo 72);[|exact I].
left;unfold Ybp;right;right;right;left;left;right;left;auto.
Qed.

Theorem YhWb {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial YhC s ->
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(YhC,s)=(Some(panSem.Return rv),t) ->
exists mid,reached YhC s YQN mid /\
evaluate(YQN,mid)=(Some(panSem.Return rv),t) /\
YaV mid bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(Yo5 s ->Yo5 mid) /\
(forall a,YA bo 72 a ->memory mid a=memory s a).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached YhC s YhC s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Yo5 s ->Yo5 s)by auto.
assert(OutW:forall a,YA bo 72 a ->memory s a=memory s a)by reflexivity.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaB p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached YhC s(YLO off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(YhWe initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New & Layout & K & KO);
assert(E:Yo5 s ->Yo5 mid)by(
intro Begin;exact(YbVD initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
assert(WO:forall a,YA bo 72 a ->memory mid a=memory s a)by(intros a I;exact(eq_trans(KO a I)(OutW a I)));
clear Word G C K KO At OutW;rename W into Word,New into G,Layout into C,WO into OutW
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhC s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty OutW)))))).
Qed.
End QcYP.

Module QcYQ.
Import Qaz.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbJ QU Qcg.
Import Parameters.
Import QG QQ.
Import Qaa Qad.
Import SourceSemantics.
Import Qab Qaj QaO QaI.
Import lemmas.
Import Qau QY Qan.
Import Qac.
Import Qar.
Import QaT.
Import Qaq.
Import alignment.
Import Qbm QbX.
Import extra.
Import option.
Import Qem Qas.
Import asm.
Import list.
Import alist.
Import Qcs.
Import ffi.
Import QKt.
Import QiW.
Import Qc4 QdU.

Import Qcb QbW.
Import QeU QhA QjG.
Import QCp.
Import Qew.
Import QLU.
Import QIu.
Import QWb QV9.
Import QC4 QhO.
Import Q0z QT3 Qei Q0p QAO QzP QKU.
Import QZA Q0A QSj Q0B QNs QWZ QgC.
Import QWS.

Import QcYN QcYO QcYP Qd2.
Import QdF.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).

 
Definition YcAw {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
exists hp segments records zones,
YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones /\
Yp3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\
Ycr segments records zones bo 88.
Lemma Yk1K {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
YcAw s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp & segments & records & zones & D & S & I & Fl & B & R & _);exists hp,segments,records,zones;exact(conj D(conj S(conj I(conj Fl(conj B R))))). Qed.
Lemma Ye42 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->YcAw s bs pl rows n bo arr tx log buf cell directory floor ->YcAw t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Prot).
exists hp,segments,records,zones;split;[exact(Yty s t hp directory segments records zones Frame Dir)|].
split;[change(Yla(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones);rewrite Frame;exact Snap|].
split;[exact(Yalj s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix)|].
exact(conj Floor(conj Bound(conj Regions Prot))).
Qed.

 
End QcYQ.

Module QdrY.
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
Import Qem.
Import asm.
Import list.
Import alist.
Import ffi.


Import QcYQ QTK QjO Qd2.
Open Scope N_scope.

 
Lemma Yczj parts records zones prefix len b bytes:
Ycr parts records zones b bytes ->
Ycr(Y8C parts prefix len)records zones b bytes.
Proof. intros((q & n & Known & Lo & Hi) & Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart]. Qed.
Lemma YgVf parts records zones prefix len r:
Ytz parts records zones r ->Ytz(Y8C parts prefix len)records zones r.
Proof. intros Sep b len0 Seg;exact(Yczj parts records zones prefix len b len0(Sep b len0 Seg)). Qed.

Theorem Yk1L {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n bo ->w2n bo+88<=floor ->
YcAw s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segs & recs & zones & Dir & Snap & Ix & Floor & Bound & Regions)Lo Hi.
destruct(YeTR s hp directory segs recs zones floor bo 88 Dir Floor Lo ltac:(lia)Hi Bound)as(D & P).
set(prefix:=bo);set(len:=88)in *.
set(more:=Y8C segs prefix len)in *.
exists hp,more,recs,zones;split;[exact D|split].
- destruct Snap as(old & fresh & O & Fs & G & Sep);exists old,fresh;split;[exact O|split;[exact Fs|split;[exact G|]]].
intros item In;exact(YgVf segs recs zones prefix len item(Sep item In)).
- split.
+ intros h old fresh H O Fs G;destruct(Ix h old fresh H O Fs G)as(r & N & W & Ord & R & A1 & A2 & Sep).
exists r;exact(conj N(conj W(conj Ord(conj R(conj A1(conj A2(YgVf segs recs zones prefix len r Sep))))))).
+ split;[exact Floor|split;[exact Bound|split]].
* unfold YPY in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Yczj _ _ _ prefix len _ _ A1)(conj(Yczj _ _ _ prefix len _ _ A2)(conj(Yczj _ _ _ prefix len _ _ A3)
(conj(Yczj _ _ _ prefix len _ _ A4)(Yczj _ _ _ prefix len _ _ A5))))).
* exact P.
Qed.
End QdrY.

Module QcYR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QUa.
Import QbT QfS Qii QdV QCp.
Import QIu Qrx QlY QLU.
Import QYa.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem YhLL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
YvI s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G Addr Fit Query Run.
pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:YvI en bs pl rows n bo arr tx log builder addr 20)
by(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(Yd8m en fin bs pl rows n bo arr tx log builder row(Yv item)addr(n2w 1)rv Me Ge Member Se T K V Fit Q Body)as(New & Words & _).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros b len a Own C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a Own C).
Qed.
End QcYR.

Module QdrZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QbT QfS Qii QdV QCp.
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.

Import QYF QcYR.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).

 
Theorem YlN7 input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
YaV s bs pl rows n bo arr tx log builder ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->YvI s bs pl rows n bo arr tx log builder addr 20 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaV t bs pl rows n bo arr tx log builder /\
forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->
w2n nib+64<=w2n a ->w2n YF<=w2n a ->memory t a=memory s a.
Proof.
intros D start Root At Nib NibBs SpBs G Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cs.
destruct(YoL block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- change(YaV(Yl t)bs pl rows n bo arr tx log builder /\
forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->
w2n nib+64<=w2n a ->w2n YF<=w2n a ->memory(Yl t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- destruct(YhLL en fin bs pl rows n bo arr tx log builder addr val
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))
ltac:(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G)Arg Fit
ltac:(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query)Mark)as(New & Keep).
assert(Gb:YaV before bs pl rows n bo arr tx log builder)by(change(YaV(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib))by(rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaN _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof Gb as(hp & xs & ys & H & Al & Max & BL & TL & _ & _ & _ & _ & _ & _ & Bounds).
split.
+ change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit.
exact(Yazp input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb NibBs U P Gb SpBs Read Time).
+ intros b len a Own C NibA SpA.
destruct(Bounds b len Own)as(_ & _ & Top).
pose proof(YjH before last a rv(YN _ _(proj1 M)_ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max ltac:(unfold YA in C;lia)Nb NibA SpA U P Read Time)Read)as W.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(Yl before)a=memory en a);rewrite Back;exact(Keep b len a Own C).
Qed.
End QdrZ.

Module Qdr0.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QF3 Qcsu.
Theorem YlNP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf rv:
mapped s -> Ya s(strlit "kb")buf ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YC6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ->
w2n bo+72<=w2n arr -> w2n bo+72<=w2n buf -> w2n buf+64<=w2n tx ->
evaluate(Ygz,s)=(Some(panSem.Return rv),t) ->
forall a,YA bo 72 a ->memory t a=memory s a.
Proof.
intros M KB Group Index BoArr BoBuf BufTx Run a Cell.
pose proof Group as(hp & old & fresh & H & Al & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(left;unfold Ybp;right;right;right;left;left;right;left;auto).
destruct(Bounds bo 72 Own)as(Low & _ & End).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Rest).
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
refine(YfpL false Ygz s s t a buf hp rv M Fit _ H _ Max _(reached_root _ _)KB Run);
try solve[unfold YA in Cell;lia].
intros vs cmd ls rt en fin val Look Site Do.
lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ycg8 false s en(proj1 M)Site)as(tab & key & value & Global & Tab & Key & Val).
destruct(Yo8 YaLs Ygz s en setter(w2n hp)
setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Heap & Grow & Limit).
destruct(Yf8N s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf M KB Fit Group
(Yfm4 _ _ _ _ _ _ _ _ _ _ _ Index)hp old fresh H B T Gr en tab h Site Global Heap)
as(q & Address & Ready & Apart).
rewrite(proj2(Yam _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)Site)),Name in Global.
injection Global as <-.
assert(Tq:Ya en(strlit "t")(Yv q))by(rewrite Address;exact Tab).
assert(Early:w2n bo+72<=w2n(Yv q))by(rewrite Address;lia).
exact(YdTe en fin h q key value val bo 72 a Ready Heap Limit
(path_mapped _ _ _ _ M Site)Tq Key Val Do Low ltac:(lia)Early Cell).
Qed.
End Qdr0.

Module Qdr1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QbT QfS Qii QdV QCp.
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Import QYF QcYR.
Import QRt.
Import Qau QXm QYi Qew Qvd QKs.
Import QaWK Qby9 QF3 QaLI QbfR Qas.
Import alignment.
Import Parameters.
Import QbtT QbCJ QbCK QhA QWZ QjG Qc4 QeU QgC Qd2 QdU.
Import QSj.
Import Q3n Qazj.
Import extra.
Import asm.
Import Qc2 QfZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP QmM Qd3.
Import QrJ Q94 Qak Qkr Qqq QaL QfB Qbs Qat.
Import Qbd Q23 Qe4 Qam.
Import QaPK.
Import QdrZ Qbwi Q3n QaW.
Import Qdr0.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).

 
Theorem YlNQ input ctxt s0 k s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
YcTU s bs pl rows n bo arr tx log builder ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n bo ->w2n bo+72<=w2n buf ->
w2n bo+72<=w2n arr ->
forall a,YA bo 72 a ->memory t a=memory s a.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
BsBo BoBuf BoArr.
set(I:=fun x:state 64 HostMemory.HostMemory=>forall a,YA bo 72 a ->memory x a=memory s a).
assert(OwnBo:Yda(Ybp bs pl rows n log bo arr builder tx)tx bo 72)
by(left;unfold Ybp;right;right;right;left;left;right;left;auto).
refine(proj1(Ycpv input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor I D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
ltac:(intros a _;reflexivity)_ _ _)).
- intros p x y Piece Mx Kx Gx Ev Ix a C.
destruct(YKu x y buf p Piece(proj1 Mx)Kx ltac:(pose proof(w2n_lt tx);lia)Ev)as(_ & Around).
change(memory y a=memory s a);rewrite(Around a ltac:(unfold YA in C;lia));exact(Ix a C).
- intros x y addr val At Gx Ax Fx Qx Ev Ix a C.
assert(Time:lower<=clock y)by(pose proof(YaN _ _ _ _ At)as E;rewrite Run,Ev in E;cbn[snd]in E;lia).
destruct(YlN7 input ctxt s0 k s x y bs pl rows n bo arr tx log builder addr nib lower val D Root At Nib
ltac:(lia)ltac:(lia)Gx Ax Fx Qx U P Ev Time)as(_ & Keep).
change(memory y a=memory s a);rewrite(Keep bo 72 a OwnBo C ltac:(unfold YA in C;lia)ltac:(unfold YA in C;lia));exact(Ix a C).
- intros x y val At Kx Gx Ix Ev Ix0 a C.
change(memory y a=memory s a);assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
rewrite(YlNP x y bs pl rows n bo arr tx log buf val
(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Kx Gx Ix BoArr BoBuf Hi Ev a C);exact(Ix0 a C).
Qed.
End Qdr1.

Module Qdr2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaq QbX QY QQ QG QJ Qaf Qaa QU QT QN Qah.
Import QCp.
Import QLU.
Import SourceSemantics.
Import QUa Qai Qan Qcs Qaj QaW.
Import Qew.
Import QWb QV9 QWJ QiO QhV QbJ Qcg.
Import QhO QTc Qas.
Import alignment.
Import QhA Qc4 QeU Qd2 QdU.
Import Parameters.
Import extra.
Import asm.
Import Qdr1.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).

 
Theorem YjZJ input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Ybk,en)=(None,fin) ->lower<=clock fin ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
YaV u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->YvD u(w_ts w)pins ->
Yp3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
YcF u hp directory segments records zones ->
Yla u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
w2n(w_bs w)<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->
forall a,YA bo 72 a ->memory z a=memory u a.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybz=Some(ValWord buf)).
{ rewrite(YaeQ body u _ Ce Full),<-(YaeQ body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaD YsQ Ybk=true)Hit));exact Nib. }
destruct(Y62 en bo arr idx w W(YMi input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(YlNQ input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ya1n pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ BsBo BoBuf BoArr).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(Yb1Q start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
pose proof(YaN _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Qdr2.

Module Qdr3.
Import QdF.
Import Qaz.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbJ QU Qcg.
Import Parameters.
Import QG QQ.
Import Qaa Qad.
Import SourceSemantics.
Import Qab Qaj QaO QaI.
Import lemmas.
Import Qau QY Qan.
Import Qac.
Import Qar.
Import QaT.
Import Qaq.
Import alignment.
Import Qbm QbX.
Import extra.
Import option.
Import Qem Qas.
Import asm.
Import list.
Import alist.
Import Qcs.
Import ffi.
Import QKt.
Import QiW.
Import Qc4 QdU.
Import Qd2.
Import Qcb QbW.
Import QeU QhA.
Import QCp.
Import Qew.
Import QLU.
Import QIu.
Import QWb QV9.
Import QC4 QhO.
Import Q0z QT3 Qei Q0p QAO QzP QKU.
Import QZA Q0A QSj Q0B QNs QgC.
Import QWS.
Import QcYN QcYO QcYP QcYQ Qdr2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation YhC:=(Yh guestFn_merge_tx_into_block).

 
Theorem YlOd input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Ybk,en)=(None,fin) ->lower<=clock fin ->
YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
YvD en(w_ts w)pins ->
YcAw en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YF<=floor ->
YaV fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell /\
(forall a,YA bo 72 a ->memory fin a=memory en a).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YF)with 2701132496 in Floor;lia).
destruct(Y14 en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YbSB b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(Ybg en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yaj b tx 16(Yv item))by(change(Yaj(Yl b)tx 16(Yv item));rewrite B0;exact Slot).
assert(Peer:YRt en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y62 en bo arr idx w W
(YMi input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=YE bs)in KeyId;rewrite <-KeyId;lia. }
assert(BoAfter:w2n(YE bs)+52<=w2n bo).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BL0 & LB0 & _).
change(w_buf w=YE bs)in KeyId;rewrite <-KeyId;lia. }
assert(BoTx:w2n bo+88<=w2n tx).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BA0 & AT0 & _);lia. }
assert(BoFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(BsBo:w2n bs<=w2n bo)by lia.
assert(BoArr:w2n bo+72<=w2n arr).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BA1 & _);lia. }
assert(BoBuf:w2n bo+72<=w2n buf)by lia.
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YaV y bs pl rows n bo arr tx log builder /\YvD y tx pins /\
YRt y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
YcAw y bs pl rows n bo arr tx log buf cell directory floor /\(forall a,YA bo 72 a ->memory y a=memory en a)).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(Ye42 en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|intros;reflexivity]. }
assert(Step:YEH YbG b Q Ydw).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(Ya2M b x tx(Yv item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YKw Ydw x Q Cx(fun _=>false)account_scan_writer(YbBJ _ x Q Cx _)ltac:(intros q X;discriminate X)Ydw ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu & Pu & Present & Cell & Current & OutU).
unfold Yvy in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(Ye42(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions & ProtBo).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\YoA h parts records zones more rs zs /\
YcF result top directory more rs zs /\Yla result top bs pl rows n bo arr tx log builder more rs zs /\
YaV result bs pl rows n bo arr tx log builder /\
Yp3 result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,YD5 tx cell pins a ->memory result a=memory u a) /\YJ8 u result bs pl rows n bo arr tx log builder /\
(forall a,YA bo 72 a ->memory result a=memory u a)).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMi input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(YhWu u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)BoAfter BoFit Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write & _ & OutG).
pose proof(YbsL input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(Yaem u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write OutG)))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YbLv input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write(YjZJ input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr))))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YOM map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)Ysj).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[Ysj List.In];tauto. }
assert(Operand:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YaSW start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yv q=Yv item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yv item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Yazx x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya6 x h0 h0 q item(YaO x h0 q Qready)
(YaO x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct(YbVB start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yad _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Operand)
as(top & more & rs & zs & V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
exists top,more,rs,zs;split;[exact V1|split;[exact V2|split;[exact V3|split;[exact V4|split;[exact V5|split;[exact V6|split;[exact V7|split;[exact V8|]]]]]]]].
intros a I;exact(YlIq start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f vs cmd ls rt v bo 88
M(Yad _ _ _ D)ToMerge Names Lookup B Under Run Gu Dir Snapshot ProtBo Operand a ltac:(unfold YA in *;lia)). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write & OutK).
split;[exact GroupResult|split;[exact(YaQf u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split.
2:{ intros a I;change(memory result a=memory en a);rewrite(OutK a I);exact(OutU a I). }
apply(Ye42 result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(YauQ h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|split].
* exact(Ya1o h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions).
* exact(YVE h parts records zones more rs zs bo 88 ProtBo ltac:(lia)Progress). }
pose proof(YaII YbG b Q outer_guard Ydw Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & (Sm0 & OutM)).
pose proof(Yk1K(Yl mid)bs pl rows n bo arr tx log buf cell directory floor Sm0)as Sm.
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:Yo5 mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:YaV tail bs pl rows n bo arr tx log builder)
by(change(YaV(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Yo5 tail)by(change(Yo5(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(YhWb start tail z bs pl rows n bo arr tx log buf cell directory floor val
M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI & KO).
pose proof(YbqY m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(YaV(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(YaV(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- intros a I;change(memory(Yl fin)a=memory en a);rewrite Last.
change(memory(Yl z)a=memory en a);rewrite Ez;change(memory m2 a=memory en a);rewrite(KO a I).
change(memory(Yl tail)a=memory en a);rewrite EqTail;exact(OutM a I).

Qed.
End Qdr3.

Module Q4l.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck Qac.
Import Qb4.
Import Qaq.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.
Import Qc1.
Import QjX.
Import QKt.
Import QeH.
Import QF3.
Import QrZ.
Import QhA.
Import QCp.
Import QQf.
Import QY1.
Import Qdf.
Import QZT QZ5.
Import QZM.
Import QqA.
Import QTb Q08.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D QLU.
Import Qsf Q0e.
Import QZk.
Import QQH.
Import QWb QV9.
Import Q09.
Import QZN.
Import QOJ.
Import Q1x QfG Q1Q.
Import QdrY Qdr3.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).

 
Theorem YhpS input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YiW u ->evaluate(YiW,u)=(None,v) ->lower<=clock v ->
Ya u(strlit "pl")pl ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)YaD=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n YF<=w2n pl ->w2n nibu+64<=w2n pl ->
YbO u bo arr pl rows n bs(pl+n2w 48)%w ->YbO u bo arr pl rows n bs(pl+n2w 56)%w ->
YbO u bo arr pl rows n bs cell ->YbO v bo arr pl rows n bs cell /\Yj v bo 64=Yj u bo 64 /\memory v cell=memory u cell.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl C48 C56 CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(YTw YalM YiW start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0 & out & _ & Out & _ & CallSite).
pose proof Whole as Run0.
destruct(YbI _ _ _ _ _ Run0 Logic.I)as(vs & pc & ls & sh & rv & t & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as <-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in * end.
assert(AtBody:reached YiW u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(YkY _ _ _ _ Whole)]]]. }
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyQ u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
destruct(YaB Qc1.fresh_tx_call _ s t rv eq_refl Run)as(mid & New & Rest).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YaVD start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid lower M Base Fresh U P Cut0 New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s(match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
 
assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct withdrawal_key_checks as(BadW & Kw).
destruct(Yft _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' & Bs' & Sk').
pose proof(YN _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
destruct sys_cut_checks as(_ & Kt & Ball & _).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yam _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yam _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(Yn _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yam _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt & z & ReadN & A1 & E1 & ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr & y & ReadP & A2 & E2 & ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yav;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as -> end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i & x & [= <-] & A3 & E3 & ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfQ(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YzK mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yav;[discriminate|apply YaS]).
destruct(YaB withdrawal_merge _ en x rv eq_refl Tail)as(fin & Merge & Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(YbBc input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(Yn _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaD=Some(ValWord nibu))
by(rewrite(proj2(Yam _ _(proj1 nibble_key_checked)YiW u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YaBg start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YC6 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(Yaem mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Y9A b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y2R bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Complete:Y9A en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(YcdR bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)
input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite <-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(MergeSite:reached wb s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s(panLang.Return(panLang.Const(n2w 0)))fin)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(Yn _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(We:YcFB suffix stop en bo arr idx w).
{ apply(YcFD suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(YcFA en w suffix stop Source)as(pins & Offsets & Pin).
assert(Nib0:FLOOKUP(globals en)YaD=Some(ValWord nibu))
by(rewrite(proj2(Yam _ _(proj1 nibble_key_checked)YiW u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof CSp as Front0;pose proof Before as Before0;pose proof NibC as Nlo.
pose proof Complete as((Wen & (Gen & _)) & Cen).
assert(MergeKey:FLOOKUP(globals en)Ybz=Some(ValWord keybuf))
by(rewrite(YaeQ s en _(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof Wen as(hpe & ae0 & de0 & ee0 & He & Ale & Hie & SkE & JE & CapE & BsE & TsE & LoE & BLE & LBE & BAE & ATE & SpE & _ & _ & _ & _ & _ & _ & OutE & _ & _ & _ & _ & _ & ApE & _).
assert(BoLo:88<=w2n bo)by lia.
assert(BoFl:w2n bo+88<=floor)by lia.
destruct(YlOd input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nibu lower directory floor
D(Yn _ _ _ _ _ _ Out Site)MergeSite Wen MergeKey ArrB Align Fit Front0 Before0 Nib0 Nlo Offsets U P Merge TimeFin Gen Pin
(Yk1L en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor Cen BoLo BoFl)
ltac:(lia)ltac:(lia))as(Gf & Cf & CellM & OutM).
assert(OutFm':forall a0,List.In a0[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory fin a0=memory en a0).
{ intros a0[<-|[<-|[]]];apply OutM;unfold YA;rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(Y62 en bo arr idx w Wen(YMi input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId & KeyLow & KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(Journal:YEB en bo arr idx).
{ rewrite KeyId in SkE,LoE,BLE,ApE.
destruct(Yd8u en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf hpe Gen He SpE ApE)as(tab & Rd).
exists hpe,(YE(w_bs w)),(w_log w),(w_bs w),tab.
exact(conj He(conj SkE(conj JE(conj CapE(conj LoE(conj BLE(conj LBE(conj BAE(conj OutE Rd))))))))). }
assert(Keys:forall key,List.In key[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals fin)key=FLOOKUP(globals en)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks key ltac:(cbn[List.In]in *;tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yao _ _ Closed(withdrawal_merge,en)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(BoKey:FLOOKUP(globals fin)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks(strlit "bo")ltac:(cbn[List.In];tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yao _ _ Closed(withdrawal_merge,en)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(OutF:YnG fin bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Gf as(hpf & _ & _ & Hf & _ & Limf & _ & TxHf & _).
apply(YjXL en fin bo arr idx OutE BoKey(proj1(evaluate_invariants _ _ _ _ Merge))OutFm').
exists hpf;split;[exact Hf|lia]. }
pose proof NibPl as NibU.
 
assert(CellKeep:forall c,YbO u bo arr pl rows n bs c ->w2n YF<=w2n c ->w2n c+8<=w2n bs ->w2n nibu+64<=w2n c ->
memory fin c=memory en c).
{ intros c Cc Sc Bc Nc.
pose proof(YyQ u s bo arr pl rows n bs c Mu eq_refl Cc)as Cs.
destruct Cs as(_ & _ & Ix' & hp' & dir' & parts' & recs' & zones' & kb' & fl' & Dir' & Views' & HF' & FR' & BN' & SkE' & BR' & CR' & KR' & SR').
destruct(YaBg start s mid lower bs pl rows n bo arr hp' dir' parts' recs' zones' kb' c fl'
M Base Fresh U P Cut0 New Src Bs Ix' Dir' Views' HF' (proj2 FR')BN' Bc SkE' BR' CR' KR' SR')
as(tx' & log' & _ & J0' & Al' & AB' & Fit' & Gr' & Cat').
pose proof Gr' as(h' & old' & fresh' & _ & _ & _ & _ & _ & _ & Ts0' & _).
rewrite Tw in Ts0';injection Ts0' as <-.
assert(J1':FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log'))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ New);exact J0').
rewrite Jw in J1';injection J1' as <-.
rewrite Eq in Gr',Cat',SkE'.
assert(Bc':w2n c+8<=w2n(w_bs w))by(rewrite<-Eq;exact Bc).
assert(MI':YC6 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer kb')kb').
{ destruct Cat' as(top & more & rs & zs & _ & _ & I & _).
exact(Yaem mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer kb')kb' more rs zs I). }
assert(In':Y9A b bo arr idx w pl rows n kb' c dir' fl').
{ apply(Y2R bo arr idx w pl rows n kb' c dir' fl' mid b eq_refl).
exact(conj(conj W(conj Gr' MI'))Cat'). }
assert(Co':Y9A en bo arr idx w pl rows n kb' c dir' fl').
{ exact(YcdR bo arr idx w pl rows n kb' c dir' fl'
ltac:(lia)Bc' Fit' ltac:(lia)ltac:(lia)
input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite <-Eq)Nlim U P b en 0 Here
In' Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof Co' as((Wen' & (Gen' & _)) & Cen').
assert(KB':FLOOKUP(globals en)Ybz=Some(ValWord kb'))
by(rewrite(YaeQ s en _(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BN').
destruct(YlOe input ctxt s0 k s en fin w pl rows n bo arr idx kb' c pins nibu lower dir' fl'
D(Yn _ _ _ _ _ _ Out Site)MergeSite Wen' KB' AB' Al' Fit' Sc Bc' Nib0 Nc Offsets U P Merge TimeFin Gen' Pin Cen'
ltac:(lia)ltac:(lia))as(_ & _ & Mc).
exact Mc. }
assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yq;pose proof(w2n_lt bs);lia).
assert(Off56:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yq;pose proof(w2n_lt bs);lia).
assert(EarlyM:forall a,YgB pl bo a ->memory fin a=memory en a).
{ intros a0[<-|[<-|[<-|[<-|[]]]]].
- apply CellKeep;[exact C48|rewrite Off48;lia|rewrite Off48;lia|rewrite Off48;lia].
- apply CellKeep;[exact C56|rewrite Off56;lia|rewrite Off56;lia|rewrite Off56;lia].
- apply OutFm';cbn[List.In];tauto.
- apply OutFm';cbn[List.In];tauto. }
assert(LoopW:forall c,c<=56 ->memory en(pl+n2w c)%w=memory b(pl+n2w c)%w).
{ intros c Hc.
assert(Off:w2n(pl+n2w c)%w=w2n pl+c)by(apply Yq;pose proof(w2n_lt bs);lia).
refine(Yhp0 input ctxt s0 k out bo arr idx w rows(w2n n)lower(pl+n2w c)%w nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P
ltac:(rewrite Off;lia)ltac:(rewrite Off,<-Eq;lia)ltac:(rewrite Off;rewrite KeyId in BLE;rewrite Eq in Plend;lia)ltac:(rewrite Off;lia)
b en 0 Here Wb Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut NibB). }
assert(BsKey:FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
{ destruct merge_bs_check as[Closed Good];exact(Yao _ _ Closed(withdrawal_merge,en)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(PayF:YazS fin pl rows n(w_bs w)).
{ rewrite<-Eq;split;[rewrite BsKey,BsE,Eq;reflexivity|].
split;[exact Low|split;[exact Plend|split;[exact Rlow|split;[exact Rend|split]]]].
- unfold Yj;rewrite EarlyM by(unfold YgB;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 48 ltac:(lia))Rslot).
- unfold Yj;rewrite EarlyM by(unfold YgB;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 56 ltac:(lia))Nslot). }
pose proof(Yhfg en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor idx idx
Geo Journal ltac:(rewrite SkE,KeyId;reflexivity)BsE JE Keys OutF PayF Gf Cf)as Pfin.
rewrite<-Eq in Pfin.
pose proof(YP _ _ _ _ Merge(YP _ _ _ _ Loop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Here))))as Mfin.
pose proof(YyQ fin x bo arr pl rows n bs cell Mfin(Yjk _ _ _ _ Done)Pfin)as Px.
split;[apply(YyQ x _ bo arr pl rows n bs cell(YP _ _ _ _ Done Mfin));[reflexivity|exact Px]|].
split.
2:{ change(memory(Yl x)cell=memory u cell);rewrite(Yjk _ _ _ _ Done).
change(memory fin cell=memory u cell);rewrite CellM.
assert(LoopCell:memory en cell=memory b cell).
{ apply(Yhp0 input ctxt s0 k out bo arr idx w rows(w2n n)lower cell nibu D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P CSp ltac:(now rewrite <-Eq)ltac:(rewrite KeyId in BLE;lia)NibC
b en 0 Here Wb Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut NibB). }
rewrite LoopCell;change(memory mid cell=memory s cell);apply Older;[assert(88<=w2n YF)by(vm_compute;discriminate)|assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia)];lia. }
 
assert(GE:Yj en bo 64=Word idx).
{ destruct OutE as(_ & _ & _ & Fs);exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(GU:Yj u bo 64=Word idx).
{ pose proof O as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fs) & _).
exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(C64:YA bo 72(bo+n2w 64)%w)
by(unfold YA;rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
unfold Yj in GE,GU|-*.
change(memory(Yl x)(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(Yjk _ _ _ _ Done);change(memory fin(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(OutM _ C64),GE,GU;reflexivity.
Qed.
End Q4l.

Module Qdr4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf Qaa Qai QrZ Qb7 QUj QdrT Q4l Qan Qcs QaL QJ QU QQ QN QT Qaj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YlNl input ctxt s0 k u v lower bo arr pl rows n bs pivot nib assertion:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YiW u ->evaluate(YiW,u)=(None,v) ->lower<=clock v ->
Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->
w2n YF<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->
YbO u bo arr pl rows n bs pivot ->
(forall cell,cells assertion cell ->w2n pl<=w2n cell) ->owned_below assertion bs ->
holds assertion(memory u) ->holds assertion(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Floor Limit H.
pose proof Cat as((_ & _ & PlBs & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _).
pose proof(Yj6R u bo arr pl rows n bs pivot ltac:(lia)Cat)as Slots.
apply(holds_local assertion(memory u) (memory v));[|exact H].
intros cell C;specialize(Floor cell C);specialize(Limit cell C).
assert(Word:YbO u bo arr pl rows n bs cell).
{ apply(YeTg u bo arr pl rows n bs pivot cell Cat);
[assert(104<=w2n YF)by(vm_compute;discriminate);lia|lia]. }
exact(proj2(proj2(YhpS input ctxt s0 k u v lower bo arr pl rows n bs cell nib
D U P At Run Cut Pl ltac:(lia)Limit Nib ltac:(lia)Sponge Before
(Slots _(or_intror(or_introl eq_refl))) (Slots _(or_intror(or_intror eq_refl)))Word))).
Qed.

Import Qbc6 QPU QZ Qfr.
Theorem YlNA input ctxt s0 k u v lower bo arr pl rows n bs pivot nib descriptors mark count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YiW u ->evaluate(YiW,u)=(None,v) ->lower<=clock v ->
Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->
w2n YF<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->
YbO u bo arr pl rows n bs pivot ->
(forall cell,cells(Y5m descriptors mark count)cell ->memory v cell=memory u cell) ->
holds(Yaaf pl descriptors mark count)(memory u) ->
holds(Yaaf pl descriptors mark count)(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Rows(Apart & Count & Values).
split;[exact Apart|split].
- apply(YlNl input ctxt s0 k u v lower bo arr pl rows n bs pivot nib _
D U P At Run Cut Pl Nib Sponge Before End Cat);[| |exact Count].
all: intros a Eq;change(a=(pl+n2w 56)%w)in Eq;subst a;
pose proof Cat as((_ & _ & PlBs & _) & _);
rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- exact(holds_local(Y5m descriptors mark count) (memory u) (memory v)Rows Values).
Qed.
End Qdr4.

Module Qb94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qb4 Qba Qbk Qmv QaU Qah QG Qaa QJ Qaf QN QT.
Import Qdj Qjk Qlj Qcs QhV QPq QtX QiO.
Theorem Yd5z input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)sys ->
reached(Yh guestFn_process_withdrawals)sys p u ->exists nib,FLOOKUP(globals u)YaD=Some(ValWord nib) /\FLOOKUP(globals(YcA start))YaD=Some(ValWord nib).
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:Ye0 Yd6 YbzY YLF(Yh guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YaBP input ctxt s0 k st D Visit)as(bs & nib & B & P & Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists nib;split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|].
exact(eq_trans(eq_sym(Y3z input ctxt s0 k st D Visit))P).
Qed.
End Qb94.

Module QcGl.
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
Import QG Qau Qaa QJ Qaf Qa3 QaL Qao Qb2 Qam QN Qai QrZ Qhj Qcr QxC Qdr4 Qbc6 QPU Qb7 QUj Qan Qcs Qab QQ QT QdP Qro QU QaN QET Qb94 Qiw QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Ygib {F}(b s:state 64 F)site args:
lreach YaW b site s ->YJ site(strlit "process_withdrawals")args ->site=YiW.
Proof.
intros Path Call.
assert(Sites:List.filter(YZD(strlit "process_withdrawals"))(subs YaW)=[YiW])by(vm_compute;reflexivity).
assert(In:List.In site(List.filter(YZD(strlit "process_withdrawals"))(subs YaW))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|].
destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
rewrite Sites in In;destruct In as[<-|[]];reflexivity.
Qed.
Lemma YlOv {F}(s t:state 64 F)ret:
evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
apply(YK8(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun v=>v=ValWord(n2w 0))).
- intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E;auto.
- vm_compute;reflexivity.
Qed.
Lemma Yfja {F}(s t:state 64 F)args p ls rt rv:
code s=Yi ->YJ YiW(strlit "process_withdrawals")args ->
QJ.entry_call s(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
evaluate(YiW,s)=(None,set_locals(locals s)t).
Proof.
intros C[_ Args] (vs & A & L & T)E.
change([Var Local(strlit "pl")]=args)in Args;subst args.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof L as S;unfold lookup_code in S;rewrite C,Fn in S;destruct(_ && _)%bool in S;[injection S as <- _ <-|discriminate S].
pose proof(YlOv _ _ _ E)as ->.
unfold YiW;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,E,bd_true by reflexivity;reflexivity.
Qed.
Theorem YjsH input ctxt s0 k b site u args p ls rt ret v lower bo arr pl rows n bs pivot descriptors mark count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lreach YaW b site u ->
YJ site(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->lower<=clock v ->
Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
YbO u bo arr pl rows n bs pivot ->
(forall a,cells(Y5m descriptors mark count)a ->memory v a=memory u a) ->
holds(Yaaf pl descriptors mark count)(memory u) ->
holds(Yaaf pl descriptors mark count)(memory v).
Proof.
intros D start U P At Path Here Entry Run Cut Pb Bs Bo Prior Writes Before.
assert(Pl:Ya u(strlit "pl")pl).
{ unfold Ya in *;rewrite(YiQ(strlit "pl")YaW b site u ltac:(vm_compute;reflexivity)Path);exact Pb. }
pose proof(Ygib b u site args Path Here)as ->.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Path))as Visit.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Visit)as C.
assert(BTime:lower<=clock b).
{ pose proof(YaH _ _ _ _(Yac _ _ _ _ Path)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock v<=clock u-1)in Le;lia. }
destruct(YqQ input ctxt s0 k b lower D U P BTime At)
as(pl0 & bs0 & bo0 & count0 & Bs0 & Order & Floor & Pl0 & _ & _ & _ & Bo0 & End & _).
unfold Ya in Pl0,Pb;rewrite Pb in Pl0;injection Pl0 as <-.
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Bo in Bo0;injection Bo0 as <-.
pose proof(YeP _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
pose proof Entry as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock u))in Inner.
destruct(Yd5z input ctxt s0 k en _ en D Inner(reached_root _ _))as(nib & Nu & Ns).
pose proof(Order nib Ns)as NibEnd.
exact(YlNA input ctxt s0 k u(set_locals(locals u)v)lower bo arr pl rows n bs pivot nib descriptors mark count
D U P Visit(Yfja u v args _ ls rt ret C Here Entry Run)Cut Pl Nu Floor NibEnd End Prior Writes Before).
Qed.

Import QeP.
Theorem YjsG input ctxt s0 k b bo bs pl descriptors mark count allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YaW b ->
Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
(forall u args p ls rt ret v,lreach YaW b YiW u ->
YJ YiW(strlit "process_withdrawals")args ->
QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->
exists arr rows n pivot,YbO u bo arr pl rows n bs pivot /\
(forall a,cells(Y5m descriptors mark count)a ->memory v a=memory u a)) ->
let P:=fun u=>holds(Yaaf pl descriptors mark count)(memory u)in
YlA YaW b P(fun f=>allow f && negb(bool_decide(f=strlit "process_withdrawals"))) ->
YlA YaW b P allow.
Proof.
intros D start U P At Pl Bs Bo Rows Inv Others site u f args p ls rt Path Here Allowed Entry v ret Run Held.
destruct(bool_decide(f=strlit "process_withdrawals"))eqn:Kind.
- apply bool_decide_spec in Kind;subst f.
pose proof(Ygib b u site args Path Here)as ->.
destruct(Rows _ _ _ _ _ _ _ Path Here Entry Run)as(arr & rows & n & pivot & Prior & Words).
exact(YjsH input ctxt s0 k b YiW u args p ls rt ret v 0 bo arr pl rows n bs pivot descriptors mark count
D U P At Path Here Entry Run(N.le_0_l _)Pl Bs Bo Prior Words Held).
- refine(Others site u f args p ls rt Path Here _ Entry v ret Run Held).
cbn beta. now rewrite Allowed,Kind.
Qed.
End QcGl.

Module QcGm.
Import Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
Import QaOx QaNh Qcq4 QcgP QbWT QG QcB Qf6 QeF QcF QaS Qan Qad Qaf Qfl QfH Qaa Qaj Qau QdB QaNP Qa2U Qmb QbyX.
Import SourceSemantics.
Import Qcq3 Qb8U QbWU Qb8V QcDK.
Import QcDL Qbc6 QcVF Qah QeY QaM.
Import Qaz.
Import QeH QaVV QaD QaZ Qd5 Qbu Qci Qag QbB Qbv6 QcDJ Qc0 Qcv QaU Qa0.
Lemma Yi15 input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
exists log hp,FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) /\Yo h hp /\
w2n log+YH<=w2n hp<=w2n Yy.
Proof.
intros D start Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct header_scan_checked as(U & Check & Read).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Site)as(st & Origin & Route).
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct(YBd start st M(Yad _ _ _ D)Origin)
as(buf & log & hp & (Sk & J & Cap & H) & _ & Fit).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Check C Route))as(t & Run & Mg).
pose proof(Yf6 _(@YgZ _)_ Read _ _ _ C Run)as Same.
assert(G:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
exists log,hp;unfold Yo;rewrite G;auto.
Qed.

Theorem YkNS input ctxt s0 k en fin ret rows descriptors:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
reached YfU en YKl rows ->
FLOOKUP(globals rows)YU0=Some(ValWord descriptors) ->
exists log,FLOOKUP(globals fin)(strlit "journal")=Some(ValWord log) /\w2n log+YH<=w2n descriptors.
Proof.
intros D start At Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq);subst en.
destruct(Yi15 input ctxt s0 k h D To)as(log & hp & J & H & Fit).
destruct(YdCO true _ fin rows hp ret(path_mapped _ _ _ _ M At)H(proj2 Fit)Run Hit)
as(dst & arr & R & W & Hd & Up & _);change(FLOOKUP(globals rows)YU0=Some(ValWord arr))in W.
rewrite Array in W;injection W as <-.
exists log;split;[|lia].
rewrite(Yao _ _(proj2(proj1 journal_globals_fixed))(YfU,_) (YN _ _(proj1 M)_ _ At)eq_refl _ _ Run);exact J.
Qed.

Theorem YhRx input ctxt s0 k block site caller descriptors:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
lreach Yjd block site caller ->FLOOKUP(globals caller)YU0=Some(ValWord descriptors) ->
exists log,w2n log+YH<=w2n descriptors /\
forall p s,reached Yjd block p s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Sites At Path Published.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeV3 start block M At)as(before & A & Edge).
destruct(Yc3R start before(proj1 M)A)as(h & en & ret & fin & H & En & Whole & Resume & To & _).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_child _ _ _ _ _ _ To Edge)as Visit.
destruct(Ye1w input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & _).
pose proof(YerP en rows caller h fin ret site(YN _ _(proj1 M)_ _ En)
Hit Whole(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Path)))as Same.
rewrite Same,Addr in Published;injection Published as <-.
destruct(YkNS input ctxt s0 k en fin ret rows arr D En Whole Hit Addr)as(log & Log & Bound).
exists log;split;[exact Bound|];intros p s Step.
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))constructor_tail resumed p s
(YN _ _(proj1 M)_ _ Resume)eq_refl(Yn _ _ _ _ _ _ Visit Step))).
exact Log.
Qed.
End QcGm.

Module QaRS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
 
Definition Yb8W(row:table_instance)(a:word 64):Prop :=
exists b n,YV row b n /\YA b n a.
End QaRS.

Module QaSy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd Qad QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Definition Ya8i(ws:word 64) (hi:N) (bs a:word 64):Prop :=
a=ws \/ (hi<=w2n a /\w2n a+8<=w2n ws) \/ a=(bs+n2w 32)%w \/ a=(bs+n2w 72)%w.

Theorem YgSP {F}(start s t:state 64 F)old next ws lo hi bs storage after index:
Yo t next ->w2n old<=w2n next<=w2n Yy ->
Y0J start s old ws lo hi bs storage ->Yboa s ->
Yv after=Yv storage ->Ybb t next after ->Yas after=20 ->
Yaj s bs 72(Yv index) ->YaM t next index ->Yas index=20 ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,Ya8i ws hi bs a ->memory t a=memory s a) ->
YiJ start t.
Proof.
intros Hp(Grow & Max)Layout Order Addr Ready Size IndexSlot Index Width D Byte W B Keep.
destruct Layout as(_ & Floor & Room & Hi & Fit & Ws & Registry & Bs & BsFit & _ & S & _ & _ & Low).
assert(Equal:forall off,off=32 \/off=72 ->memory t(bs+n2w off)%w=memory s(bs+n2w off)%w).
{ intros off[->| ->];apply Keep;unfold Ya8i;auto. }
assert(Field:forall off tab,off=32 \/off=72 ->Yaj s bs off tab ->Yaj t bs off tab).
{ intros off tab O(Dom & V);split;[now rewrite D|unfold Yj;now rewrite Equal]. }
split.
- exists next,ws,lo,hi,bs,after;split;[exact Hp|]. unfold Y0J.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[apply(YSs start s t ws lo hi Registry D Byte);[apply Keep;left;reflexivity|intros a L U;apply Keep;right;left;auto]|]].
split;[now rewrite B|split;[lia|split]].
+ exists next,index;exact(conj Hp(conj(Field 72 _(or_intror eq_refl)IndexSlot)(conj Index Width))).
+ split;[rewrite Addr;exact(Field 32 _(or_introl eq_refl)S)|split;[exact Ready|split;[exact Size|now rewrite Addr]]].
- apply(YcBO s t W B);[|exact Order].
intros base off tab K Off(Dom & V);rewrite Bs in K;injection K as <-.
split;[now rewrite <-D|unfold Yj in *;rewrite Equal in V by exact Off;exact V].
Qed.
Theorem YcyQ {F}(start s t:state 64 F)old next ws lo hi bs storage index:
Yo t next ->w2n old<=w2n next<=w2n Yy ->
Y0J start s old ws lo hi bs storage ->Yboa s ->
Yaj s bs 72(Yv index) ->YaM s old index ->Yas index=20 ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,Ya8i ws hi bs a \/Yb8W storage a \/Yb8W index a ->memory t a=memory s a) ->
YiJ start t.
Proof.
intros Hp Range Layout Order Slot Index Width D Byte W B Keep.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ready & Size & _).
apply(YgSP start s t old next ws lo hi bs storage storage index Hp Range Layout Order eq_refl);try assumption.
- destruct Ready as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(Ylh s t old next _ _ _(table_lanes storage)_ Content(proj1 Range)Wd eq_refl D Byte).
intros b n a Seg Cell;apply Keep;right;left;exists b,n;auto.
- apply(YpT t old next index(proj1 Range));apply(Yed s t old index Index D Byte).
intros b n a Seg Cell;apply Keep;right;right;exists b,n;auto.
- intros;apply Keep;auto.
Qed.
End QaSy.

Module QaQv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Definition Ybvu {F}(s:state 64 F)hp bs:=exists x,Yaj s bs 32(Yv x) /\Yas x=20 /\Ybb s hp x.
Lemma YfvU {F}(s:state 64 F)hp bs old:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall x,List.In x old ->Ybb s hp x) ->Ybvu s hp bs.
Proof.
intros R Items.
assert(Pick:forall kinds xs,List.Forall2(YaP s bs)kinds xs ->List.In(Build_record_table 32 20 24 32)kinds ->
exists x,List.In x xs /\Yaj s bs 32(Yv x) /\Yas x=20).
{ intros kinds xs Rep;induction Rep as[|r x rs ys Rep Rest IH];[contradiction|].
intros[Eq|In];[subst r;exists x;split;[now left|exact(conj(proj1 Rep)(proj1(proj2 Rep)))]|].
destruct(IH In)as(z & Zin & Row);exists z;split;[now right|exact Row]. }
destruct(Pick _ _ R ltac:(cbn[block_rows List.app List.In];tauto))as(x & In & Slot & Width).
exists x;exact(conj Slot(conj Width(Items _ In))).
Qed.


Theorem Yfnb {F}(t:state 64 F)next bs pl rows n bo arr tx log builder:
Yo t next ->YaV t bs pl rows n bo arr tx log builder ->Ybvu t next bs.
Proof.
intros Hp(hp & oldrows & fresh & Ptr & Al & Lim & BsRange & TxRange & Bs & Tx & Reps & _ & _ & Group & _).
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
apply(YfvU t next bs oldrows Reps);intros x H.
destruct(Y2c t next _ _ Group)as(Items & _);exact(proj1(Items x ltac:(apply in_or_app;now left))).
Qed.
Theorem YeZP {F}(start s t:state 64 F)old next ws lo hi bs storage:
Yo t next ->w2n old<=w2n next<=w2n Yy ->
Y0J start s old ws lo hi bs storage ->Yboa s ->
Ybvu t next bs ->
YcB t bs ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,Ya8i ws hi bs a ->memory t a=memory s a) ->
YiJ start t.
Proof.
intros Hp Grow Layout Order(x & Slot & Width & Ready) (ht & index & Ht & Idx & Link & IdxSize)D Byte W B Keep.
unfold Yo in Hp,Ht;rewrite Hp in Ht;injection Ht as <-.
assert(Back:forall off tab,(off=32 \/off=72) ->Yaj t bs off tab ->Yaj s bs off tab).
{ intros off tab O(Dom & V);split;[now rewrite <-D|unfold Yj in *;rewrite Keep in V;[exact V|unfold Ya8i;destruct O as[->| ->];auto]]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Field) & _).
destruct(Back 32 _(or_introl eq_refl)Slot)as(_ & New);rewrite Field in New;injection New as Eq.
exact(YgSP start s t old next ws lo hi bs storage x index Hp Grow Layout Order(eq_sym Eq)Ready Width(Back 72 _(or_intror eq_refl)Idx)Link IdxSize D Byte W B Keep).
Qed.
End QaQv.

Module QcYS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import Qf8 Qaz Qbc QjW.
Theorem Yfne {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder(buf:word 64) (size:N):
Yda(Ybp bs pl rows n log bo arr builder tx)tx buf 64 ->size<=64 -> YaV s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)size ->
YiJ start s ->YiJ start t.
Proof.
intros Scratch Size(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Low Gl D Byte W((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaC]) ->
Yaj s bs(record_offset spec)(Yv peer) ->Ybb s hp peer ->List.In peer old).
{ intros spec peer I(_ & S)P;destruct(Ybg s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y2c s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(Ya6 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaC index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Next:Yo t hp)by(unfold Yo;now rewrite Gl).
apply(YcyQ start s t hp hp ws lo hi bs storage index Next ltac:(lia)Layout Order Ix Link IdxSize D Byte);try now rewrite Gl.
intros addr[Control|Rows].
- apply W;left;destruct Control as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Away:forall item,List.In item old ->Yb8W item addr ->memory t addr=memory s addr).
{ intros item In(b & len & Seg & C);assert(All:List.In item(old++fresh))by(apply in_or_app;auto).
pose proof(proj2(proj1 Group item All)buf 64 b len Scratch Seg)as Apart.
unfold YS in Apart;unfold YA in C;apply W;lia. }
destruct Rows as[StWord|IxWord];[exact(Away storage StIn StWord)|exact(Away index IxIn IxWord)].
Qed.
End QcYS.

Module Qdr5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QcYS QkF.
Theorem Yi8J {F}(start s t:state 64 F)p buf bs pl rows n bo arr tx log:
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
evaluate(p,s)=(None,t) ->YiJ start s ->YiJ start t.
Proof.
intros Piece M K Low Hi Group Run.
destruct(YKu s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Around).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(Yfne start s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf 64);try assumption;try lia.
- left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
- apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
Qed.
End Qdr5.

Module QbOx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Theorem Yfge {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros owns(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaC]) ->
Yaj s bs(record_offset spec)(Yv peer) ->Ybb s hp peer ->List.In peer old).
{ intros spec peer I(_ & S)P;destruct(Ybg s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y2c s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(Ya6 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaC index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
destruct(Ybg s tx _ _ row Tx Member)as(pre & item & post & -> & ((_ & Field) & Size & _)).
rewrite Slot in Field;injection Field as Addr.
rewrite app_assoc in Group,Unique.
destruct(Yapa s t hp owns(old++pre)item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite <-Addr;exact T)K V Run)as(stop & a & P & Align & Span & Kept & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YcyQ start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize D Byte).
- exact(Yao _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
- intros addr[Control|Rows].
+ apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold Ybp;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct Rows as[(b & len & S & C)|(b & len & S & C)];apply(Keep b len addr);try exact C;right;
[exists storage|exists index];split;try exact S;apply in_or_app;left;apply in_or_app;now left.
Qed.
End QbOx.

Module Qcs1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QdV QbOx.
Theorem YhkZ {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key:
YaV s bs pl rows n bo arr tx log builder ->mapped s ->
96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->YiJ start s ->YiJ start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp & old & fresh & Ptr & Al & Lim & Room & _ & _ & Ts & _ & Tx & _).
set(spec:=Build_record_table 8 20 24 32).
assert(Member:List.In spec tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)key(proj1 M)Ts Slot Arg Run)as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Se:Yj en tx(record_offset spec)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset spec)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Bound:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
apply(YsW start fin t Exit).
exact(Yfge start en fin bs pl rows n bo arr tx log builder spec(Yv item)key(n2w 1)ret Ge Member Se Me T K V ltac:(change(w2n key+20<=dimword 64);lia)
(Yxd bs pl rows n log bo arr builder tx key 20 Low High Bound)Body(YsW start s en Entry Own)).
Qed.
End Qcs1.

Module QcYT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import Ql2 Qjc QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Theorem Yi81 {F}(start s t:state 64 F)bs hp item key value ret:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall stop,Yo t stop ->Ybvu t stop bs) ->
Yo s hp ->Yaj s bs 72(Yv item) ->YaM s hp item ->Yas item=20 ->
YIV(Yv item)(array_order(table_arrays_at item))(YcT(table_arrays_at item))key hp(Yas item) ->
mapped s ->Ya s(strlit "t")(Yv item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->YiJ start s ->
YiJ start t.
Proof.
intros Bs Al Lim Storage H Slot R Size Rel M T K V Run((old & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & _ & St & _).
rewrite Bs in B;injection B as <-.
unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _ & Above);specialize(Above _ Slot).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow).
assert(After:exists target,Yv target=Yv item /\Yas target=Yas item /\YaM t stop target).
{ destruct(Yb7g s t hp item key(Word value)ret R H Al Lim Rel M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(YpT t hp stop item(proj1 Grow)Same)]].
- unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
lazymatch type of Moved with YaM _ _ ?r => exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target & Addr & Width & Done).
pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Lay & _).
destruct(Yccf s _ hp _ _ _ pos _ key _ _ Lay End Al Lim Rel)as(Sep & Fit).
pose proof(YbiI s t hp item key value ret R H Lim Sep Fit M T K V Run)as Cells.
assert(Control:forall a,Ya8i ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Cells(n2w 88)(w2n bs+80-88)a).
- right;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Floor;lia.
- destruct Lay as((NL & NE & _) & KL & KE & _);unfold Ynz,YS;change(w2n(n2w 88:word 64))with 88;repeat split;left;lia.
- unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Floor.
destruct A as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Linked:YcB t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom & S);split;[now rewrite D|unfold Yj;rewrite Control;[exact S|unfold Ya8i;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(YeZP start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Storage stop Ptr)Linked D Byte);[| |exact Control].
- exact(Yao _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QcYT.

Module Qcs2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qrx QlY QcYT Qk2 QrC.
Local Abbreviation mark := (Yh guestFn_record_pre_state_read).
Theorem YlOb {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:
YaV s bs pl rows n bo arr tx log builder ->mapped s ->
96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->
evaluate(mark,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp & _ & _ & H & Al & Lim & _ & _ & Bs & _).
pose proof Own as((h & ws & lo & hi & base & storage & _ & _ & _ & _ & _ & _ & Ws & _ & B & _ & (top & item & Ptr & Slot & Row & Size) & St & _) & Order).
rewrite Bs in B;injection B as <-. unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(_ & _ & Before);specialize(Before _ Slot).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)as(en & fin & rv & k & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as <-.
destruct(Ya6e s t bs pl rows n bo arr tx log builder key ret M Active Low High Arg Run)as(After & _).
apply(YsW start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Se:Yaj en bs 72(Yv item))by(change(Yaj(Yl en)bs 72(Yv item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
apply(Yi81 start en fin bs hp item key(n2w 1)rv Bg Al Lim);try assumption.
- intros stop P;apply(Yfnb fin stop bs pl rows n bo arr tx log builder P).
change(YaV(Yl fin)bs pl rows n bo arr tx log builder);rewrite <-Exit;exact After.
- exact(YhL s en hp item Entry Row).
- left;left;rewrite Size;lia.
- exact(YsW start s en Entry Own).
Qed.
End Qcs2.

Module Qcik.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QdV QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import QlY Qam.
Definition block_lookup_tail:=Ymp pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qcp QajQ.
Local Abbreviation opttail:=(Ymp(Yh guestFn_get_account_optional)).
End Qcik.

Module QcGn.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QdV QbOx.
Import QaW QNJ Qrx Qcs1 Qcs2 Qip QBj Qcp Qcik QaB Qaf QJ Qa0.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Theorem YlOj {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder addr rv:
let group:=fun u=>YaV u bs pl rows n bo arr tx log builder in
mapped s ->group s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall before last v,reached opt s after_block_read before ->Ya before(strlit "addr")addr ->
group before ->YiJ start before ->evaluate(after_block_read,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->YiJ start last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiJ start s ->YiJ start t.
Proof.
intros group M Active Lo Hi A Witness Run Own.
assert(GroupFrame:forall u z,Yl z=Yl u ->group u ->group z).
{ intros u z E G;change(group(Yl z));rewrite E;exact G. }
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(proj1(Ybus s u bs pl rows n bo arr tx log builder addr M Active Lo Hi A Mark))as U.
pose proof(YhkZ start s u bs pl rows n bo arr tx log builder addr Active M Lo Hi A Mark Own)as Ru.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(YsW start u t Frame Ru).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(GroupFrame u m Frame U)as Gm.
pose proof(proj1(Ybus m z bs pl rows n bo arr tx log builder addr Mm Gm Lo Hi Key Again))as Gz.
pose proof(YhkZ start m z bs pl rows n bo arr tx log builder addr Gm Mm Lo Hi Key Again(YsW start u m Frame Ru))as Rz.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(YsW start z t(eq_trans Final Same)Rz).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(GroupFrame z en Entry Gz)as Ge.
pose proof(proj1(Ya6e en f bs pl rows n bo arr tx log builder addr r Me Ge Lo Hi Ae Record))as Gf.
pose proof(YlOb start en f bs pl rows n bo arr tx log builder addr r Ge Me Lo Hi Ae Record(YsW start z en Entry Rz))as Rf.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(YsW start last t(eq_trans Final Last)(Witness before last v Visit Ab(GroupFrame f before Exit Gf)(YsW start f before Exit Rf)End Time)).
Qed.
End QcGn.

Module Qcs3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import SourceSemantics.
Import Qcm QG QJ Qaf Qaa QfW QfN Qcp Qbf QbF6 Qc1 Qdj Qcs Qaj Qai.
Lemma YdRH {F}(s:state 64 F)hp row a:
Ybb s hp row ->Yb8W row a ->
w2n(Yv row)<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(Base & Width & Wide & Content)(b & len & Seg & Cell).
pose proof(Ycu s hp _ _ _ _ Content Base Wide b len Seg)as(_ & _ & Top).
destruct Content as(_ & _ & _ & _ & _ & pos & idx & live & slots & ((NL & NE & _) & KL & KE & _) & _).
unfold YA in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yhq0 input ctxt s0 k en last nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->YiJ start en ->YiJ start last.
Proof.
intros D start At Initial Nib Prior Saved Run((hp & ws & lo & hi & bs & storage & H & Layout) & Order).
pose proof Layout as(Lim & _ & Floor & Hi & WsEnd & Ws & Registry & Bs & BsFit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & StLow & ILow);specialize(ILow _ Ix).
pose proof Registry as(_ & _ & _ & Nibble & _);specialize(Nibble nib Initial).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YN _ _ Cs _ _ At).
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YcyQ start en last hp next ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yao _ _(proj1 decoder_keeps_ws) (after_block_read,en)C eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (after_block_read,en)C eq_refl _ _ Run).
- intros a Where;apply(YjH en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a 0 rv D At H Lim);try assumption;try apply N.le_0_l;
destruct Where as[[->|[(L & U)|[->| ->]]]|[Storage|Index]];try rewrite Yq by(pose proof(w2n_lt hp);lia);
try pose proof(YdRH en hp storage a Ready Storage);
try pose proof(YdRH en hp index a(proj1 Link)Index);lia.
Qed.
End Qcs3.

Module Qdr6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import Qli QI7 Qe2 QIu Qc9 Qe0.
Theorem YlEk {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp row key:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
Yaj s bs 72(Yv row) ->YaM s hp row ->Yas row=20 ->
YvI s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->
let a:=table_arrays_at row in Yoi(Yv row)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride row)key 20.
Proof.
intros(top & old & fresh & Ptr & A & High & BF & TF & Bs & Ts & Bl & Tx & ND & Group & Bounds)H(_ & Slot)R Width Query Fit a.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Ybg s bs _ _ YaC Bl ltac:(apply in_or_app;right;now left))as(pre & item & post & E & ((_ & S) & _)).
change(Yj s bs 72=Word(Yv item))in S;rewrite Slot in S;injection S as Addr.
assert(I:List.In item old)by(rewrite E;apply in_elt).
destruct(Y2c s hp _ _ Group)as(IG & _).
assert(Eq:row=item)by(apply(Ya6 s hp hp row item(proj1 R)(proj1(IG item ltac:(apply in_or_app;now left))));congruence).
subst item.
specialize(Query hp old fresh Bl Tx Group).
assert(Away:forall q,List.In q fresh ->Yat(YV q)row).
{ intros q J;apply(proj2 Group);try(apply in_or_app;auto).
rewrite E,<-app_assoc,map_app in ND;cbn[map]in ND;intros Same.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv row)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & _ & pos & nxt & live & slots & Lay & _).
pose proof Lay as(_ & _ & _ & _ & Size & _);rewrite Width in Size.
apply Ycy9;[lia|exact Size|exact Fit| |].
- intros x X;destruct(Query x X)as(q & b & len & J & Seg & Cell).
pose proof(Yc1 s hp q b len(proj1(proj1 Group q ltac:(apply in_or_app;now right)))Seg);unfold YA in Cell;lia.
- intros x X;destruct(Query x X)as(q & b & len & J & Seg & Cell).
destruct(proj1(YeZ _ _)(Away q J)b len Seg)as(Hd & Ks & Ns & Os).
unfold YbRt;pose proof(contained_outside _ _ _ _ _ Cell Hd);pose proof(contained_outside _ _ _ _ _ Cell Ks);
pose proof(contained_outside _ _ _ _ _ Cell Ns);pose proof(contained_outside _ _ _ _ _ Cell Os);tauto.
Qed.
End Qdr6.

Module Qdr7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import Ql2 Qjc QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QDl Qdr6 QIu Qb5 Qbn.
Theorem Yj8V {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp item key value ret:
YaV s bs pl rows n bo arr tx log builder ->
Yo s hp ->Yaj s bs 72(Yv item) ->YaM s hp item ->Yas item=20 ->
YvI s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "t")(Yv item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros Active H Slot R Size Query Fit M T K V Run((old & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Active as(front & _ & _ & Ptr0 & Al & Lim & _ & _ & Bs & _).
unfold Yo in Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & _ & St & _).
rewrite Bs in B;injection B as <-.
unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _ & Above);specialize(Above _ Slot).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow).
pose proof(YlEk s bs pl rows n bo arr tx log builder hp item key Active H Slot R Size Query Fit)as Q.
destruct(Yd8m s t bs pl rows n bo arr tx log builder YaC(Yv item)key value ret M Active
ltac:(apply in_or_app;right;now left) (proj2 Slot)T K V Fit Query Run)as(New & Words & Counts).
assert(After:exists target,Yv target=Yv item /\Yas target=Yas item /\YaM t stop target).
{ destruct(Y8U s t hp item key value ret R H Al Lim ltac:(rewrite Size;exact Q)M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(YpT t hp stop item(proj1 Grow)Same)]].
- unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
lazymatch type of Moved with YaM _ _ ?r => exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target & Addr & Width & Done).
assert(Control:forall a,Ya8i ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Words(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybp;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Floor.
destruct A as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Linked:YcB t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom & S);split;[now rewrite D|unfold Yj;rewrite Control;[exact S|unfold Ya8i;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(YeZP start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Yfnb t stop bs pl rows n bo arr tx log builder Ptr New)Linked D Byte);[| |exact Control].
- exact(Yao _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End Qdr7.

Module Qdr8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qrx QlY QcYT Qk2 QrC.
Local Abbreviation mark := (Yh guestFn_record_pre_state_read).
Import QIu Qdr7.
Theorem Yj8X {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:
YaV s bs pl rows n bo arr tx log builder ->mapped s ->
YvI s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->Ya s(strlit "addr")key ->
evaluate(mark,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros Active M Query Fit Arg Run Own;pose proof Active as(hp & _ & _ & H & Al & Lim & _ & _ & Bs & _).
pose proof Own as((h & ws & lo & hi & base & storage & _ & _ & _ & _ & _ & _ & Ws & _ & B & _ & (top & item & Ptr & Slot & Row & Size) & St & _) & Order).
rewrite Bs in B;injection B as <-. unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(_ & _ & Before);specialize(Before _ Slot).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)as(en & fin & rv & k & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as <-.
apply(YsW start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Se:Yaj en bs 72(Yv item))by(change(Yaj(Yl en)bs 72(Yv item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Q:YvI en bs pl rows n bo arr tx log builder key 20)
by(change(YvI(Yl en)bs pl rows n bo arr tx log builder key 20);rewrite Entry;exact Query).
exact(Yj8V start en fin bs pl rows n bo arr tx log builder hp item key(n2w 1)rv Ge Pe Se(YhL s en hp item Entry Row)Size Q Fit Me T K V Body(YsW start s en Entry Own)).
Qed.
End Qdr8.

Module Qdr9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QdV QbOx.
Import QaW QNJ Qrx Qcs1 Qcs2 Qip QBj Qcp Qcik QaB Qaf QJ Qa0.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qau QcGn Qb94 Qcs3 QG Qai.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Import QIu Qdr8.
Theorem Yjep input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry block_lookup_tail s ->
YaV s bs pl rows n bo arr tx log builder ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->YvI s bs pl rows n bo arr tx log builder addr 20 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Root At G Addr Fit Query U P Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Lookup.
destruct(YoL block_lookup_tail s s t addr rv(reached_root _ _) (YN _ _(proj1 M)_ _ Lookup)Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- exact(YsW start s t Fr Own).
- assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:YvI en bs pl rows n bo arr tx log builder addr 20)
by(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
pose proof(Yj8X start en fin bs pl rows n bo arr tx log builder addr val Ge
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Lookup Visit))Q Fit Arg Mark(YsW start s en Eq Own))as R.
destruct(Yd5z input ctxt s0 k entry _ before D Root(Yn _ _ _ _ _ _ At Reach))as(nib & Now & Initial).
exact(YsW start last t Exit(Yhq0 input ctxt s0 k before last nib rv D(Yn _ _ _ _ _ _ Lookup Reach)Initial Now U P Read(YsW start fin before Back R))).
Qed.
End Qdr9.

Module Qdsa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Section Protect.
Context {F:Type}(s:state 64 F)(hp ws:word 64)(hi:N)(bs:word 64)(storage index:table_instance).
Lemma Yk7E old fresh owns(covered:word 64->N->Prop):
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
YdC s hp owns(old++fresh) ->
Yaj s bs 32(Yv storage) ->Ybb s hp storage ->
Yaj s bs 72(Yv index) ->Ybb s hp index ->
w2n YF<=hi ->hi<=w2n ws ->w2n ws+8<=w2n bs ->w2n bs+80<=w2n hp ->
covered(n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->YV r b len ->covered b len) ->
forall a,Ya8i ws hi bs a \/Yb8W storage a \/Yb8W index a ->
exists b len,covered b len /\YA b len a.
Proof.
intros Block Group St Ready Ix Link Floor Hi Early BsFit Prefix Segments.
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaC]) ->
Yaj s bs(record_offset spec)(Yv peer) ->Ybb s hp peer ->List.In peer old).
{ intros spec peer I(_ & S)P;destruct(Ybg s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y2c s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(Ya6 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaC index);[apply in_or_app;right;now left|exact Ix|exact Link]).
intros addr[Control|Rows].
- exists(n2w 88),(w2n bs+80-88);split;[exact Prefix|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Rows as[(b & len & Seg & Cell)|(b & len & Seg & Cell)];exists b,len;split;try exact Cell;
[exact(Segments storage b len StIn Seg)|exact(Segments index b len IxIn Seg)].
Qed.
End Protect.
End Qdsa.

Module QcGo.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import Qdsa.
Theorem YgS9 {F}(start s t:state 64 F)hp stop bs old fresh owns(protected:word 64->N->Prop):
Yo s hp ->Yo t stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
YdC s hp owns(old++fresh) ->protected(n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->YV r b len ->protected b len) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,protected b len ->YA b len a ->memory t a=memory s a) ->
YiJ start s ->YiJ start t.
Proof.
intros H P Span Bs Block Group Prefix Sep Dom Byte Ws1 Bs1 Keep((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
apply(YcyQ start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte Ws1 Bs1).
intros a Cell;destruct(Yk7E s hp ws hi bs storage index old fresh owns protected Block Group St Ready Ix(proj1 Link)ltac:(lia)Hi Early BsFit Prefix Sep a Cell)as(b & len & R & In).
exact(Keep b len a R In).
Qed.
End QcGo.

Module Qdsb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QaJI QaJJ QaJK Qeb QiB QMi Qh3.
Import Qaun QF3 Qaqo.
Import QiI QdJ Qc4 QmA QzI QgC Qpv QasK QeU QjO QVJ Qcb.
Import QcGo QkF Qg6 Qmd QeY.
Example alloc_preserves_replay_globals:
keeps_key(strlit "ws")Ynx Ygz=true /\ keeps_key(strlit "bs")Ydm Ygz=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yi8s {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ygz s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
YaV s bs pl rows n bo arr tx log region ->
YC6 s bs pl rows n bo arr tx log region buf ->
evaluate(Ygz,s)=(Some(panSem.Return rv),t) ->YiJ initial s ->YiJ initial t.
Proof.
intros region M Base Root Low Before Hi Align KB(hp & old & fresh & H & A & Max & BL & TL & Bs & Ts & B & T & Unique & Gr & Bounds)Index Run.
destruct(Index hp old fresh H B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch).
set(owns:=YLc bs tx(old++fresh)).
assert(Sep:Yat(YtV owns buf)r).
{ intros b k c len[O|O]Seg;[exact(Apart b k c len O Seg)|exact(Scratch b k c len O Seg)]. }
assert(Range:forall b k,YtV owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(YgU s hp _ _ _ _ Content L Wide b k Seg).
- unfold sourceBase in Low;lia. }
destruct(Yac8 initial s t hp r buf rv owns M Base Root H A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(YgS9 initial s t hp top bs old fresh _ owns H Ptr Span Bs B Gr(or_introl(conj eq_refl eq_refl))_ D Byte _ _ _).
- intros q b k In Seg;right;right;exists q;split;[apply in_or_app;auto|exact Seg].
- exact(Yao _ _(proj1 decoder_keeps_ws)(Ygz,s)(YN _ _(proj1 M)_ _ Root)(proj1 alloc_preserves_replay_globals)_ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init)(Ygz,s)(YN _ _(proj1 M)_ _ Root)(proj2 alloc_preserves_replay_globals)_ _ Run).
- intros b k x O Cell;apply(Words b k x O Cell);unfold YA in Cell.
destruct O as[(-> & ->)|[(-> & ->)|(q & In & Seg)]].
+ change(w2n(n2w 88:word 64))with 88 in Cell;unfold sourceBase in Low;lia.
+ lia.
+ assert(Buf:Yda(Ybp bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold Ybp,region;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YS in *;lia.
Qed.
End Qdsb.

Module Qdsc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QXm QYF QYi Qew Qvd QKs Qcp.
Import QaWK Qby9 QF3 QaLI QbfR Qar Qas.
Import alignment.
Import Parameters.
Import QbtT QbCJ QbCK QhA QWZ QjG Qc4 QeU QgC Qd2 QdU.
Import QSj.
Import Q3n Qazj.
Import Qbwi Qdr5 Qdr9 Qdsb QkF QaEZ.
Theorem Yjct input ctxt s0 k entry s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->
reached(Yh guestFn_process_withdrawals)entry index_body s ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
YcTU s bs pl rows n bo arr tx log builder ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->
YiJ start s ->YiJ start t.
Proof.
intros D start builder Root At KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Own.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Ycpv input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins 0 rv hp directory segments records zones floor(YiJ start)D Full KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run(N.le_0_l _) (YsW start s(Yl s)eq_refl Own))as Transfer.
apply(YsW start(Yl t)t eq_refl).
refine(proj1(Transfer _ _ _)).
- intros p x y Piece Mx Key Active Do O;apply(YsW start y(Yl y)eq_refl).
exact(Yi8J start x y p buf bs pl rows n bo arr tx log Piece Mx Key Low Hi Active Do(YsW start(Yl x)x eq_refl O)).
- intros x y addr val Visit Active Arg Fit Q Read O;apply(YsW start y(Yl y)eq_refl).
exact(Yjep input ctxt s0 k entry x y bs pl rows n bo arr tx log builder addr val D Root(Yn _ _ _ _ _ _ At Visit)Active Arg Fit Q U P Read(YsW start(Yl x)x eq_refl O)).
- intros x y val Visit Key Active Ix Alloc O;apply(YsW start y(Yl y)eq_refl).
refine(Yi8s start x y bs pl rows n bo arr tx log buf val M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full Visit)_ Low Hi Align Key Active Ix Alloc(YsW start(Yl x)x eq_refl O)).
change(w2n YF)with 2701132496 in Floor;unfold sourceBase;lia.
Qed.
End Qdsc.

Module Qdsd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm Q0q QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QhO QbtT QTc QF3 Qas.
Import alignment.
Import Qbwi QhA Qc4 QeU Qd2 QdU QgC.
Import QSj.
Import Qdsc QkF.
Theorem YhWw input ctxt s0 k body en w pl rows n bo arr idx buf(cell:word 64)pins nib b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->

reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
YaV u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->YvD u(w_ts w)pins ->
Yp3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
YcF u hp directory segments records zones ->
Yla u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
YiJ start u ->YiJ start z.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor Own.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybz=Some(ValWord buf)).
{ rewrite(YaeQ body u _ Ce Full),<-(YaeQ body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaD YsQ Ybk=true)Hit));exact Nib. }
destruct(Y62 en bo arr idx w W(YMi input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(Yjct input ctxt s0 k body u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins val
hp directory segments records zones floor D Root Full Key Ni NL Floor Before ltac:(lia)Align Hi(Ya1n pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run Own).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(Yb1Q start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
Qed.
End Qdsd.

Module Qdse.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import Qf8 Qaz Qbc QjW.
Import QcYS.
Theorem Yhwv {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=YE bs in YaV s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YiJ start s ->YiJ start t.
Proof.
intro buf;apply(Yfne start s t bs pl rows n bo arr tx log builder buf 52).
- exact(active_key_region bs pl rows n bo arr tx log builder).
- lia.
Qed.
End Qdse.

Module Qdsf.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qf8 Qaz.
Import alignment.
Import QbOx QaEZ QkF.
Theorem YjCb {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YiJ start s ->YiJ start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(YsW start fin t Exit).
exact(Yfge start en fin bs pl rows n bo arr tx log builder row(Yv item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body(YsW start s en Entry Own)).
Qed.
End Qdsf.

Module Qdsg.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qdse Qdsf QaEZ QkF QaGu.
Lemma YeZW {F}(start s t:state 64 F):
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YiJ start s ->YiJ start t.
Proof.
intros Same D B(Live & O);injection Same as Mem G;split.
- apply(YcWt start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(YcBO s t);try now rewrite G.
+ intros bs off tab _ _(H & V);split;[now rewrite <-D|unfold Yj in *;now rewrite Mem in V].
+ exact O.
Qed.
Import Qd4 Qaq Qbn.
Theorem Yhwo {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(YeZW start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(YeZW start s en Before De Be Own)as Oe.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;
pose proof(Yhwv start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(YsW start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(YjCb start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write(YsW start z u eq_refl Oz))as Om.
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(YeZW start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qdsg.

Module QcGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Import QavM QhA Qby8 Qd2 QawL QasK QeU QgC Qc4 QjO Qaqp QavK QavL QYj QatW QIu.
Import QSj.
Import QaxS Qaum QahT.
Theorem YhW6 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones frame f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcF u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
(forall a,cells frame a ->exists base len,Ycr segments records zones base len /\YA base len a) ->
forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f YaME)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f QC4.YOM)by(cbn[QC4.YOM map List.In]in *;tauto).
pose proof(Ybm8 f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(Ya1e en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1g en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(Ya1f en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1h en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
destruct Snapshot as(old & fresh & Bl & Tx & Group & Sep).
assert(EntryDir:Yaan u frame).
{ refine(Yclk u hp directory key segments(YJH records zones)frame bs pl rows n bo arr tx log builder old fresh
(YbVA u hp directory segments records zones Dir)A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right)base len Sg)).
- intros x X;destruct(Geometry x X)as(base & len & R & Cell);exact(proj1(YaMP _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base & len & R & Cell);exact(proj2(YaMP _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Yaan x frame)by(intros x Here;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(Yahq false)x ->YaDI x frame)by(intros x Here;apply Ybe3;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(Ybqy start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run).
intros x Here;exact(Ybqx cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QcGp.

Module QcYU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Import QavM QhA Qby8 Qd2 QawL QasK QeU QgC Qc4 QjO Qaqp QavK QahT QavL QYj QatW Qaum QIu.
Import QSj.
Import QcGp Qmd.
Theorem YhW3 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcF u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
exists stop,Yo z stop /\w2n hp<=w2n stop<=w2n Yy /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\
FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\
forall base len a,Ycr segments records zones base len ->YA base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f YaME)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Safe:YjK[]cmd=true /\YhO cmd=true /\excludes_site YlV Yl9 cmd=true /\
keeps_key(strlit "bs")Ydm cmd=true /\keeps_key(strlit "ws")Ynx cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)
|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)
|lookup_merge_table_body Look(Yh guestFn_add_code_change)
|lookup_merge_table_body Look(Yh guestFn_add_storage_write)
|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)
|lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Ws).
destruct(Yhk cmd u z(w2n hp)rv C Marks Pure NoInit
(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound))))Run)as(stop & Ptr & Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(Yao _ _(proj1 decoder_keeps_ws)(cmd,u)C Ws _ _ Run)|split;[exact(Yao _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=Y4p(YA q len)(memory u)).
refine(YhW6 start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv
M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End QcYU.

Module Qdsh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Import QavM QhA Qby8 Qd2 QawL QasK QeU QgC Qc4 QjO Qaqp QavK QahT QavL QYj QatW Qaum QIu.
Import QSj.
Import QcGp Qmd.
Import QcYU QcGo QkF.
Theorem YhW4 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcF u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
Ycr segments records zones(n2w 88)(w2n bs+80-88) ->
YiJ start u ->YiJ start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(YhW3 start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop & Ptr & Grow & Ws & B & Keep).
destruct Snapshot as(old & fresh & Bl & Tx & Group & Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(YgS9 start u z hp stop bs old fresh _(Ycr segments records zones)
(proj1 Dir)Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End Qdsh.

Module Qdsi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Import QavM QhA Qby8 Qd2 QawL QasK QeU QgC Qc4 QjO Qaqp QavK QahT QavL QYj QatW Qaum QIu.
Import QSj.
Import QcGp Qmd.
Import QcYU QcGo QkF.
Import Qdsh QTK QdU QmA.
Theorem YhW5 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones floor f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcF u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->Yvr directory records zones floor ->
YiJ start u ->YiJ start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(YeTR u hp directory segments records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia) (proj2 Range))as(Directory & Prefix).
refine(YhW4 start en b u z bs pl rows n bo arr tx log builder hp directory(Y8C segments prefix len)records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old & fresh & Bl & Tx & Group & Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p & n0 & Part & Lo & Hi) & Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End Qdsi.

Module Qdsj.
Import Qas.
Import Base.
Import words.
Import panSem.
Import Qa9 Qar QaO QaI QY Qbm.

Lemma Yit6 {F}(s:state 64 F)bs specs items:
List.Forall2(YaP s bs)specs items ->List.NoDup(map Yv items) ->
forall x y,List.In x specs ->List.In y specs ->x<>y ->
exists r q,List.In r items /\List.In q items /\YaP s bs x r /\YaP s bs y q /\Yv r<>Yv q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(Qbm.Ybg s bs more rest y Rows Y)as(pre & q & post & Eq & By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(Qbm.Ybg s bs more rest x Rows X)as(pre & r & post & Eq & Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite <-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r & q & Ir & Iq & Bx & By & Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.

Import Qbb Qad QaG Qaq.
Open Scope N_scope.




Import Qand.



Import QaA Qbn Qb5 QbC.
End Qdsj.

Module Qdsk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import Qdsj.
Lemma YhN4 {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:
List.Forall2(YaP s bs)specs items ->List.NoDup(map Yv items) ->
YdC s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->
Yj s bs(record_offset row)=Word(Yv item) ->
Yaj s bs(record_offset spec)(Yv peer) ->Ybb s hp peer ->
List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot(_ & Bind)Ready.
destruct(Yit6 s bs specs items Rows ND row spec Ir Is Ne)as(x & y & Ix & Iy & ((_ & X) & _) & ((_ & Y) & _) & Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(Y2c s hp owns items Group)as(G & _).
assert(E:peer=y)by(apply(Ya6 s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End Qdsk.

Module Qdsl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import Qy2 Qdsk QG Qaf QJ Qaa Qab.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Theorem YhwQ {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
mapped start ->reached QG.entry_call start union_body s ->
YaV s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
record_offset br<>32 ->record_offset br<>72 ->Yj s bs(record_offset br)=Word dst ->
Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros owns M At(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes NotSt NotIx D S Dst Src Run((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:YdC s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map Yv old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Yf38 start s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer
ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[YaC]) ->br<>spec ->Yaj s bs(record_offset spec)(Yv peer) ->Ybb s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(YhN4 s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence)Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers YaC);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YcyQ start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yao _ _(proj1 decoder_keeps_ws) (union_body,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (union_body,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr[Control|Rows].
+ apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold Ybp;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct Rows as[(b & len & Seg & Cell)|(b & len & Seg & Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End Qdsl.

Module Qdsm.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QCf QUs QWS QKU.
Import QV1 Qdsl QaEZ QkF.
Theorem YlOF {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:
mapped initial ->reached QG.entry_call initial(YLO off)s ->
List.In off[24;8;40;16;48] ->YaV s bs pl rows n bo arr tx log builder ->
evaluate(YLO off,s)=(None,t) ->YiJ initial s ->YiJ initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(YaIu off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
apply(YsW initial end_ t Exit).
apply(YhwQ initial en end_ bs pl rows n bo arr tx log builder br tr(Yv target) (Yv source)val M
(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(YsW initial s en Entry Own).
Qed.
End Qdsm.

Module Qdsn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QCf QUs QWS QKU.
Import QV1 QaB Qi5 Qbi.
Local Abbreviation body := (Yh guestFn_merge_tx_into_block).
Import Qdsm QaEZ QkF.
Theorem YhwT {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:
mapped initial ->reached QG.entry_call initial body s ->
YaV s bs pl rows n bo arr tx log builder ->
96<=w2n bs ->Yaj s tx 32 storage ->Yj s storage 24=Word(n2w 0) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->YiJ initial s ->YiJ initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).

do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaB p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s(YLO off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);
pose proof(YlOF initial st mid bs pl rows n bo arr tx log builder off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Own)as NextReplay;
destruct(Yfnn initial st mid bs pl rows n bo arr tx log builder(n2w 88)storage off M
(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G ltac:(reflexivity)Prior Slot Count Run)as(New & NewSlot & NewCount & K);
clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:Yo5 u)end.
{ exists tx,storage;destruct G as(h & old & fresh & _ & _ & _ & _ & _ & _ & T & _);exact(conj T(conj Slot Count)). }
exact(YsW initial _ t(YbqY _ t rv Outer R)Own).
Qed.
End Qdsn.

Module Qdso.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QTc QC4 QhO.
Import QJS Q0z QF3 Qas QT3 Qei Q0p QAO QzP QZ2 QKU Q0q.
Import alignment.

Import Qtn QZA Q0A QSj Q0B QNs QbW Qcb QWZ Qaz QjG Qc4 QeU QgC Qd2 QdU QhA Qac.

Import Qem Qdsd Qdsg Qdsi Qdsn QkF QaEZ.
Theorem YhVX input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(Ybk,en)=(None,fin) ->
YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
YvD en(w_ts w)pins ->
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YF<=floor ->w2n(w_bs w)+80<=floor ->
YiJ start en ->YiJ start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YF)with 2701132496 in Floor;lia).
destruct(Y14 en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YbSB b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(Ybg en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yaj b tx 16(Yv item))by(change(Yaj(Yl b)tx 16(Yv item));rewrite B0;exact Slot).
assert(Peer:YRt en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y62 en bo arr idx w W
(YMi input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=YE bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YiJ start y /\YaV y bs pl rows n bo arr tx log builder /\YvD y tx pins /\
YRt y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact(YsW start en(Yl en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YEH YbG b Q Ydw).
{ intros x out r It Body Good Init.
pose proof Init as(_ & Gx & _ & Px & _ & _).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(Ya2M b x tx(Yv item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YKw Ydw x Q Cx(fun _=>false)account_scan_writer(YbBJ _ x Q Cx _)ltac:(intros q X;discriminate X)Ydw ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(InitialReplay & Gu & Pu & Present & Cell & Current).
unfold Yvy in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & AlignU & LimitU & _ & FitTx & BsU & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Change:YiJ start result /\exists top more rs zs,w2n h<=w2n top /\YoA h parts records zones more rs zs /\
YcF result top directory more rs zs /\Yla result top bs pl rows n bo arr tx log builder more rs zs /\
YaV result bs pl rows n bo arr tx log builder /\
Yp3 result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,YD5 tx cell pins a ->memory result a=memory u a) /\YJ8 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMi input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
split;[exact(Yhwo start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run(YsW start(Yl u)u eq_refl InitialReplay))|].
destruct(Ybcn u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(YbsL input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(Yaem u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
split;[exact(YhWw input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor(YsW start(Yl u)u eq_refl InitialReplay))|].
destruct(YbLv input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge(N.le_0_l _)B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YOM map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)Ysj).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[Ysj List.In];tauto. }
assert(Query:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YaSW start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yv q=Yv item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yv item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Yazx x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya6 x h0 h0 q item(YaO x h0 q Qready)
(YaO x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
split.
* refine(YhW5 start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M(Yad _ _ _ D)ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia)ltac:(lia)HeapFloor(YsW start(Yl u)u eq_refl InitialReplay));lia.
* refine(YbVB start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yad _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay & top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact(YsW start result(Yl result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(YaQf u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(YauQ h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(Ya1o h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YaII YbG b Q outer_guard Ydw Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM & Gm & Pins & _ & Value & _).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:Yo5 mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
apply(YsW start z fin Last).
refine(YhwT start tail z bs pl rows n bo arr tx log builder tab val M(Yn _ _ _ _ _ _ ToMerge E)
ltac:(change(YaV(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)
ltac:(lia)ltac:(change(Yaj(Yl tail)tx 32 tab);rewrite EqTail;exact Slot32)
ltac:(change(Yj(Yl tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero)TailRun _).
apply(YsW start(Yl mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End Qdso.

Module Qdsp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QdV QbOx.
Import QaW QNJ Qrx Qcs1 Qcs2 Qip QBj Qcp Qcik QaB Qaf QJ Qa0.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qau QcGn Qb94 Qcs3 QG Qai.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Theorem Yjem input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry opt s ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
YaV s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Opt)as At.
apply(YlOj start s t bs pl rows n bo arr tx log builder key rv(path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(Yd5z input ctxt s0 k entry _ before D Root(Yn _ _ _ _ _ _ Opt Visit))as(nib & Now & Initial).
exact(Yhq0 input ctxt s0 k before last nib v D(Yn _ _ _ _ _ _ At Visit)Initial Now Prior Saved End Ready).
Qed.
End Qdsp.

Module Qdsq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QoD QGp Q3m Q16 QeY QdK.
Import Qth.
Import QJ Qaf Qab Qmd Qe4 QaS1 QkF QbF6 QaEZ.
Theorem YjTV {F} root(start owner s t:state 64 F)ret:
mapped s ->reached root start(Yh guestFn_get_account)s ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,rt)) ->
reached root start(Yh guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
YiJ owner z) ->YiJ owner t.
Proof.
intros Map Site Run Optional.
rewrite Yvf in Site,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(args & pc & ls & rt & val & z & last & A & L & At & Get & Next & Tail & Exit & _).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(YsW owner z b eq_refl Z)as B.
pose proof B as((hp & ws & lo & hi & bs & storage & Hp & Hi & _) & _).
destruct(YaB(If YpQ YfY panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
apply(YsW owner u t Exit).
destruct(YpI _ _ _ _ Test)as[(flag & _ & _ & Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(YP _ _ _ _ Get Map).
destruct(Yp8 _(Ytr(w2n hp))_(YapD(w2n hp))YfY eq_refl b u None Mb(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YfY,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(Yao _ _(proj1 block_pointer_after_init) (YfY,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(Yavp b u hp Mb Hp Hi Call);lia).
apply(YcZW owner b u hp Hp D WS BS W B).
exact(YcWs owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds)D Byte WS BS W(proj1 B)).
Qed.
End Qdsq.

Module Qdsr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QdV QbOx.
Import QaW QNJ Qrx Qcs1 Qcs2 Qip QBj Qcp Qcik QaB Qaf QJ Qa0.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qau QcGn Qb94 Qcs3 QG Qai.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Import Qdsp Qdsq.
Theorem Yjej input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry(Yh guestFn_get_account)s ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
YaV s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Visit))as Ms.
apply(YjTV withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Arg;rewrite Arg in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(Yjem input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(YsW start s en eq_refl Own))end.
Qed.
End Qdsr.

Module QcYV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QaD Qge Qck Qcs3.
Theorem Yjlc {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:
YaV s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->Yo s hp ->Yo t next ->w2n hp<=w2n next<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
YwP s t hp log ->YiJ start s ->YiJ start t.
Proof.
intros(h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Log Hp Next Span D Byte W B Journal((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & WsEnd & Ws & _ & Bg & Fit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in Bg;injection Bg as <-. unfold Yo in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as <-;injection Old as <-;injection H as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaC]) ->
Yaj s bs(record_offset spec)(Yv peer) ->Ybb s hp peer ->List.In peer old).
{ intros spec peer I(_ & S)P;destruct(Ybg s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y2c s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(Ya6 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaC index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,Yb8W row a ->~(w2n log<=w2n a<w2n log+YH)).
{ intros row In a(b & len & Seg & Cell)Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_ & Apart).
pose proof(Apart log YH b len ltac:(left;right;right;right;left;right;auto)Seg)as Dis.
unfold YA in Cell;unfold YS in Dis;lia. }
apply(YcyQ start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a[Control|[S|I]].
- apply Journal;destruct Control as[->|[(L & U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(YdRH s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(YdRH s hp index a(proj1 Link)I))|exact(Away _ IxIn a I)].
Qed.
End QcYV.

Module Qdss.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import Qx8 Qayi Qav.
Import QbX QaWL.
Import QcYV QbOx QaEZ QkF Qbm.
Theorem YlN6 {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")(w_wr w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YiJ start s ->YiJ start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)(w_wr w)key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YbTp s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yjlc start s en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wr & _).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_ & _ & _ & _ & _ & _ & Room & _).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(YsW start fin t Frame).
exact(Yfge start en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve
ltac:(change(w2n key+20<=dimword 64);lia)(Yxd(w_bs w)pl rows n(w_log w)bo arr builder(w_ts w)key 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Fit)Call Pre).
Qed.
End Qdss.

Module QbOy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qac Qae Qan QaG Qg6 QtX Qar.
Open Scope N_scope.
Import QaD6 Qk2 Qcd QY QU.
Import Qbf Qjc QaGu QeE Qa4 Qaq QZ.
Import QaEZ QkF.
Import QaRS Qagh.
Import QaO QaSy Qa9 Qbb QbI QbX Qad.
Import alignment.
Import QN QT QaQv QPs Qsz Qaka QQ Qgr QZ QU Qaq Qah Qmd QeY Qa4 Qfu.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QaT Qbn Qb5 Qfv Qbm QbW Qfp Qii Qbx Qa9.
Import QdV QbOx.
Import Qat QQf Qx8 Qayi Qbe QbN Qgh QT9 Qa0 QaB Qak Qdl.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:YaNo P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(YC3 TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:Yl t=Yl s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Y9z s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YaB(YC3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u & Call & End).
exact(frame u t(eq_trans Exit(Yjk _ _ _ _ End))(Put en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma YfO1 s t ret:mapped s ->P s ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(YaB(Yyz(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u & ClearRun & Rest).
destruct(YaEY s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A ClearRun)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ ClearRun);exact A).
destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z & SetIt & End).
apply(frame z t(Yjk _ _ _ _ End));exact(set_call u z(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YP _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem YciX s t val ret:mapped s ->P s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_call s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YP _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q b last ret eq_refl Tail)as(z & Test & End)end.
lazymatch goal with |- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Yjk _ _ _ _ End)).
destruct(YpI _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(YaEY b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(frame fin z Exit(YfO1 en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End QbOy.

Module Qdst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import Qx8 Qayi Qav.
Import QbX QaWL.
Import QcYV QbOx QaEZ QkF Qbm.
Import Qdss QaMM Qb3k QbOy QA0 QT9 Qdl Qac QaGu.
Import Qas.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w /\group s /\YiJ start s.
Local Lemma stable:YaNo P.
Proof.
intros s t Mem G D B(St & Gr & Live & O);split;[exact(Y9B bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(YcWt start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(YcBO s t);try now rewrite G.
+ intros bs off tab _ _(Dom & Field);split;[now rewrite <-D|unfold Yj in *;now rewrite Mem in Field].
+ exact O.
Qed.
Local Lemma put s t e1 e2 key val:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->
evaluate(YC3 TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M(St & Gr & Own)E1 E2 Run.
split;[exact(YbmF s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(Yfi8 s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wr & _).
assert(Dst:eval s(YC5 TransactionWrite)=Some(ValWord(w_wr w)))by(eapply YAZ;[exact Ts|exact Wr]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with |- YiJ _ ?fin=>fin end in exact(YsW start z fin eq_refl(YlN6 start en z bo arr idx w key val rv pl rows n builder M
(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St)Gr Log Lo Hi eq_refl eq_refl eq_refl Body(YsW start s en eq_refl Own)))end.
Qed.
Theorem YiTS s t key val ret:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->withdrawal_tables s bo arr idx w ->group s ->YiJ start s ->
Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->YiJ start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(YQn u z rv Mu(YbSF _ _ _ _ _(proj1 H))Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(stable u z Mem G D B H). }
exact(proj2(proj2(YciX P key stable(fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi)Empty s t val ret M(conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End Qdst.

Module Qdsu.
Import Qaa.
Import QbC6 Qas QbM.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qdsr QbSZ Qdst QaEZ QbF6 QkF.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Theorem YiTT input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->reached withdraw entry credit_body s ->
let layout:=ActiveLayout pl rows count builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(Yn _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Yab7,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(Yn _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.

assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out(Yn _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(Yjej input ctxt s0 k entry en z(w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D(Yn _ _ _ _ _ _ Out Parent)Enter U P(proj2 Input)ltac:(unfold sourceBase in Lo;lia)ltac:(lia)eq_refl Look(YsW start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp & Ya2q & read_arrays & write_arrays & H & Al & Hi & _).
destruct(YaB YW4 YUa b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YaVz b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached Yaq out YUa u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(YQ1 _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywb st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached Yaq out Ywb mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(YbpA st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)StoreRun)as(Gm & Keep).
assert(Fm:YaN7 b mid hp(Yaa hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(Yaa hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(YcW b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybi _ _ _ _ StoreRun))as Lmid.
destruct(YaB(Yyz(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Y9z mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
assert(Rb:YiJ start b)by exact(YsW start z b eq_refl Rz).
destruct Fm as(Gl & Older);assert(Hn:Yo mid(Yaa hp(n2w 56)))by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:YiJ start mid).
{ apply(YcZW start b mid hp H Dom Ws Bs0 Older Rb).
exact(YcWs start b mid hp _ H Hn ltac:(lia)(proj2 Range)Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout)mid en bo arr idx w Entry Sm)as Sen.
apply(YsW start f t(eq_trans End(eq_trans Finish(eq_trans(Yjk _ _ _ _ R)Exit)))).
exact(YiTS start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(YsW start mid en Entry Rmid)K Val Ev).
Qed.
End Qdsu.

Module Qdsv.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbSZ QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import Qdsu QaEZ QkF QZ5.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Theorem YlOw input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->reached withdraw entry withdraw_credit_call s ->
let layout:=ActiveLayout pl envrows n builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(withdraw_credit_call,s)=(None,t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Parent Site)))).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
lazymatch goal with |- YiJ _ ?fin=>apply(YsW start z fin eq_refl)end.
exact(YiTT input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path
((complete_tables_at_frame_layout layout)s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(YsW start s en eq_refl Own)).
Qed.
End Qdsv.

Module Qdsw.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qche Qbli QbfL Qc5 Qb86 Qbda QeP QaKb QEE.
Import Qbjz Qcrv QkF QaEZ QbL.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Qfo QcEm QU.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Definition YlNm f := bool_decide(f=strlit "create_ether" \/ f=strlit "incorporate_tx_into_block").
Local Definition allowed f := bool_decide(f=strlit "state_fresh_tx") || returning_frame_reader 8 f || YlNm f.
Local Definition journal(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.



Lemma Yjk8 {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->YiJ start s ->YiJ start t.
Proof.
intros E Own;destruct Own as[Live Order];pose proof Live as(hp & ws & lo & hi & bs & storage & Ptr & Bound & _).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact(conj Live Order).
lazymatch goal with |- YiJ _ ?fin =>
apply(YcZW start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);
apply(YcWs start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all: try(unfold Yo in *;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all: try(cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all: try(intros;reflexivity).
all: match goal with |- ?G => idtac G end.
Qed.
End Qdsw.

Module Qdsx.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbSZ QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QZ5 Qdsv Qdsw QkF QaGu QaEZ.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Theorem YlNV input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->reached withdraw entry withdrawal_iteration s ->
let layout:=ActiveLayout pl envrows count builder in
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(withdrawal_iteration,s)=(None,t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YxH _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(YxH _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?YM0)=_=>set(b:=YM0)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Parent A2)))).
destruct(Yb4y _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(Ya3 _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:Ya en(strlit "w")(Ygh rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:YiJ start en).
{ destruct(YsW start s b eq_refl Own)as(Lb & Ob);split.
- apply(YcWt start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(YcBO b en);try now rewrite G.
+ intros bs off tab _ _(H & V);split;[now rewrite <-Dom|unfold Yj in *;now rewrite Mem in V].
+ exact Ob. }
pose proof(YlOw input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(Yjk8 start mid after _ _ Clear Mid)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
eapply(YsW start z);[reflexivity|]. exact(YsW start last _ Exit(YsW start after last F Cl)).
Qed.
End Qdsx.

Module Qdsy.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbOw QY1 QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbSZ QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QZ5 Qdsx QaEZ QkF.
Local Abbreviation withdraw := (Yh guestFn_process_withdrawals).
Theorem YlOa input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in
w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
forall s t j,reached withdraw entry(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->YiJ start s ->YiJ start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out(Yn _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(YlNV input ctxt s0 k out entry(dec_clock s)mid bo arr idx w rows j n pl envrows count builder D Out Parent Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Log Order Lo Size Live Rows Iw U P Body(YsW start s(dec_clock s)eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Kept).
Qed.
End Qdsy.

Module Qdsz.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QCp QWb QV9.
Open Scope N_scope.

Theorem Yjel input ctxt s0 k entry p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->
reached(Yh guestFn_process_withdrawals)entry p s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(Y62 s bo arr idx w Tables
(YMi input ctxt s0 k entry p s D Root Site))as(Key & Above & _).
rewrite <-Key in Above.
destruct Tables as(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ahead & _);lia.
Qed.
End Qdsz.

Module Q1R.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Import Qan Qcs.
Import Qd4 QkP Qaw QbL Qba Qah QaN Qai QcL Qax Qiq Qf9 QbG.
Import QGp.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import words.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Import Qui.
Import Qd4 Qbk6 Qbk7 Qx0 Qtl Qah.
Import QaCc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcF Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->Ycw s limit ->Ycw t limit.
Proof.
intros(G & Dom & End & Mem)Fit L;apply(Yqm s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YF)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qcrv QaEZ QkF.
Theorem Yksx {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YiJ start s ->YiJ start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y7 s).
{ refine(YkX fresh_tx_site start s Qc1.fresh_tx_call 0(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with |- YiJ _ ?fin =>
exact(YsW start z fin eq_refl(Yf1H start en z v Ms Arenas Exec(YsW start s en eq_refl Own)))end end.
Qed.
End Q1R.

Module Qbpw.
Import QV9 QWb.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import QRt.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Import Qbeo QbSn Qil QaY Qd3.
Import QZM.
Import Qdf QaX QqA QKy QjX Qd4.
Import QeC.
Import QTb Q08 QrZ.
Import Q0C QZ5 QaXN QY1.
Import QWJ Qew QaWU QbX Qbn.

Import QF3 QhW Qas.

Import QMv QlC Q0D QZT Qem Qc4 Qd2 QdU QhA QLU Qbef Qaz.
Import Qdso Qdsy Qdsz Q1R QaEZ QkF Qb94 QtX Qdj.
Theorem YhpQ input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_withdrawals)s ->
YEB s bo arr idx ->withdrawal_inputs s pl rows n bs ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->
YGz s bs pl rows n bo arr ->
YcF s hp directory parts records zones ->Y0K s hp bs parts records zones ->
Yvr directory records zones floor ->w2n arr+128<=floor<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n(YE bs)+64<=w2n arr+128 ->
Ycr parts records zones bs 80 ->
Ycr parts records zones cell 8 ->
Ycr parts records zones keybuf 64 ->
Ycr parts records zones(YE bs)52 ->
YiJ start s ->YiJ start t.
Proof.
intros D start Out Site O(Pl & Bs & Low & Plend & Rlow & Rend & Rslot & Nslot)U P Run Wcell
InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(YaB Qc1.fresh_tx_call _ s t rv eq_refl Run)as(mid & New & Rest).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp & ws & lo & hi & base0 & storage & Old & Layout) & Ord).
pose proof Layout as(_ & _ & Above & BefWs & _ & Ws & Registry & Base0 & _ & _ & Storage & _).
rewrite Wcell in Ws;injection Ws as <-. rewrite Bs in Base0;injection Base0 as <-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd & _).
assert(Front:w2n YF<=w2n cell)by lia.
pose proof(Yksx start s mid M Base Fresh U P New Own)as NewReplay.
destruct(YaVD start s mid 0 bo arr idx M Base Fresh U P(N.le_0_l _)New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid 0 M Base Fresh U P(N.le_0_l _)New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & Sk & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pl).
assert(At:reached(Yh guestFn_process_withdrawals)s(match Yh guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt & z & ReadN & A1 & E1 & ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr & y & ReadP & A2 & E2 & ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yav;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as -> end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i & x & [= <-] & A3 & E3 & ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfQ(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.

assert(BodyLoop:reached(Yh guestFn_process_withdrawals)s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YzK mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(We:YcFB suffix stop en bo arr idx w).
{ apply(YcFD suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)0 D Out(YbBc input ctxt s0 k out _ b bo arr idx w D Out Here Wb)Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop).
apply N.le_0_l. }
destruct(YaB withdrawal_merge _ en x rv eq_refl Tail)as(fin & Merge & Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite <-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(YbBc input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(YaBg start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P(N.le_0_l _)New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:YC6 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(Yaem mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Y9A b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y2R bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(Complete:Y9A en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(YcdR bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)
input ctxt s0 k out rows(w2n n)0 D Out Order Rlow ltac:(now rewrite <-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop(N.le_0_l _)). }
assert(MergeSite:reached(Yh guestFn_process_withdrawals)s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)Ybz=Some(ValWord keybuf))
by(rewrite(YaeQ s en _(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(YcFA en w suffix stop Source)as(pins & Offsets & Pin).
destruct(Yd5z input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite)as(nib & Nib & Nib0).
pose proof Registry as(_ & _ & _ & Nibble & _);specialize(Nibble nib Nib0).
pose proof(Yjel input ctxt s0 k s _ b bo arr idx w D(Yn _ _ _ _ _ _ Out Site)BodyLoop Wb)as LogBound.
assert(Replay:YiJ start en).
{ refine(YlOa input ctxt s0 k out s bo arr idx w rows(w2n n)pl rows n(BuilderKeyBuffer keybuf)D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop(conj Wb Group)Rw _ Nw(N.le_0_l _)Loop(YsW start mid b eq_refl NewReplay)).
- now rewrite <-Eq.
- unfold b;apply YaS. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(YE(w_bs w))).
{ destruct(Y62 en bo arr idx w(proj1 We) (YMi input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))as(_ & K & _);exact K. }
pose proof(YhVX input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor
D(Yn _ _ _ _ _ _ Out Site)MergeSite(proj1 We)MergeKey ArrB Align Fit Front Before Nib ltac:(lia)Offsets U P Merge
(proj1(proj2(proj1 Complete)))Pin(proj2 Complete)ltac:(lia)ltac:(lia)ltac:(lia)Replay)as After.
eapply(YsW start x);[reflexivity|].
exact(YsW start fin x(Yjk _ _ _ _ Done)After).
Qed.
End Qbpw.

Module Qbpx.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbF6 QaGu Qah Qmd QaCc Qba QkP QbFZ.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qche Qbli QbfL Qc5 Qb86 Qbda QeP QaKb QEE.
Import Qbjz Qcrv QkF QaEZ QbL.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Import QU QaU Qdy QrZ Q8d Qac.
Import extra.
Import finite_map.
Example withdrawal_unique_call:
YeS(Qdy.invokes_name(strlit "process_withdrawals"))QG.entry_call=[YiW].
Proof. vm_compute;reflexivity. Qed.
Theorem YgMo {F}(start caller:state 64 F)site args body ls rt pl:
code start=Yi ->reached QG.entry_call start site caller ->
YJ site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->
Ya caller(strlit "pl")pl ->
site=YiW /\args=[Var Local(strlit "pl")] /\body=Yh guestFn_process_withdrawals /\
Ya(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:Qdy.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(Yc9 _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_ & <-). destruct Enter as(vs & Args & Found & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as <-.
rewrite(YN _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Found)as(m & E & Arg & ->);injection E as <-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End Qbpx.

Module QwD.
Import Qc5.
Import QlC QhW Qc4 QdU Qd2 Qaz QaD QjG Qrg Qd4 Qad QaL.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT Qaf QJ QU QQ QG Qai QaW Qc0 Qav Qau QrZ QbR Qaa Qaj Qab Qac.
Import QRt.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QTb QeC QCp Qck QiW.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import Qsf Q0e.
Import QW0 Qbpw QaEZ QkF.
Import Qbpx QtE QeP Qb2 Qao Qa3.
Definition YTH f:=YagU f && negb(bool_decide(f=strlit "process_withdrawals")).
Theorem YhV5 input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YaW b ->
(forall s ws,lreach YaW b YiW s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
YiJ start s ->YbSC s ws) ->
YlA YaW b(YiJ start)YTH ->
YlA YaW b(YiJ start)YagU.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold YTH;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Here))as At.
assert(Is:site=YiW).
{ assert(Hit:Qdy.invokes_name(strlit "process_withdrawals")site=true)
by(destruct site;cbn[YJ]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(QaU.Yc9 _ _ _ _ _(proj1 M)At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(YsW start(Yl caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper & cell & lo & hi & base & row & Old & Layout) & _).
pose proof Layout as(_ & _ & _ & _ & _ & Ws & _).
destruct(Supply caller cell Here Ws Pre)as(bo & arr & idx & pl & rows & n & bs & Journal & (Pl & Fields) & Index &
hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
destruct(YgMo start caller YiW args body ls rt pl(proj1 M)At Calls Enter Pl)as(_ & Args & -> & Arg).
destruct(YTw YalM YiW start caller 0 withdrawal_after_block_record M(Yad _ _ _ D)U P At(N.le_0_l _))as(b0 & out & _ & Out & _ & CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:QeC.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:Yl en=Yl caller)by(reflexivity).
pose proof(Yty caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs /\w2n bs+80<=w2n hp).
{ pose proof Fields as(_ & PlBase & PlEnd & _).
pose proof(proj1 Block)as(base1 & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))base1 len R)as(_ & _ & Top).
lia. }
pose proof(Ygtw caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl
pl rows n bo arr parts records zones(proj1 Dir)Index Views)as V.
pose proof(Ygtz caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl
pl rows n bo arr(proj1 Dir) (proj1 E)eq_refl eq_refl Index)as I.
apply(YsW start z(Yl z)eq_refl).
exact(YhpQ input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor
D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg
(YsW start caller en Same Pre)).
Qed.
End QwD.

Module Qbnl.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf Qa3 QQ Qac Qb2 QrZ Qdh Qdm Qej Qd9 QdP Qci Qbs Qaa Qag Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation YaLp := (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody := (Yh guestFn_process_unchecked_system_transaction).
Lemma Yg4H {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s YiW caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiW caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad & _)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Yfo withdraw_name a s YiW caller[Var Local(strlit "pl")]Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Definition YbOy {F} root(start s t:state 64 F):=
exists en z v,reached root start sysbody en /\Yl en=Yl s /\
evaluate(sysbody,en)=(Some(panSem.Return v),z) /\Yl t=Yl z.
Lemma Yd5A {F} root(start s caller:state 64 F)args tail:
let site:=Seq(panLang.Call(Some(None,None))YaLp args)tail in
code start=Yi ->reached root start site s ->lreach site s YiW caller ->
exists t,evaluate(panLang.Call(Some(None,None))YaLp args,s)=(None,t) /\YbOy root start s t /\ locals t=locals s /\reached root start tail t /\lreach tail t YiW caller.
Proof.
intros site C At Path.
destruct(Yg4H s caller(panLang.Call(Some(None,None))YaLp args)tail eq_refl Path)as(t & Run & Rest).
destruct(YcW s t None YaLp args Run)as(body & ls & rt & v & z & Enter & Eval & Exit & Loc).
assert(Fn:FLOOKUP Yi YaLp=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End Qbnl.

Module QdsA.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf Qa3 QQ Qac Qb2 QrZ Qdh Qdm Qej Qd9 QdP Qci Qbs Qaa Qag Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation YaLp := (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody := (Yh guestFn_process_unchecked_system_transaction).
Import Qcw Qcv Qbnl Qa0.
Theorem YhIf {F}(start b caller:state 64 F):
mapped start ->reached QG.entry_call start YaW b ->
lreach YaW b YiW caller ->
exists a h v,evaluate(Yk3,b)=(None,a) /\YbOy QG.entry_call start b a /\locals a=locals b /\
reached QG.entry_call start YqL a /\
reached QG.entry_call start Yke h /\
memory h=memory a /\globals h=globals a /\memaddrs h=memaddrs a /\be h=be a /\
FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\
evaluate(Yhl,h)=(None,v) /\YbOy QG.entry_call start h v /\locals v=locals h /\
reached QG.entry_call start Yib v /\lreach Yib v YiW caller.
Proof.
intros M Outer Path.
destruct(Yd5A QG.entry_call start b caller Yk9 YqL(proj1 M)Outer Path)
as(a & Beacon & First & L & At & Rest).
destruct history_prefix_shape as(Shape & _ & Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad & _)|(q & m & Edge & R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in * end.
destruct(Yg4H u caller YEv Yke eq_refl R)as(h & Hash & Later).
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & Byte & _).
pose proof(Yf6 _(@YgZ F)_ Pure u h None Cs Hash)as MG.
assert(HAt:reached QG.entry_call start Yke h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply YwQ;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(Yd5A QG.entry_call start h caller Yi4p Yib(proj1 M)HAt Later)
as(v & History & Second & Lv & Last & Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _(conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(YeV(strlit "pl")(YEv,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End QdsA.

Module QdsB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qb7 QW0 QeC QrZ QmI Qb0 Qam Qcw QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaN Qai QaW Qey Qck QdT QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import Qwp Qd9 QdP Qa3 Qao.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation operand := ([Var Local(strlit "pl")]).
Lemma YcFF {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s YiW caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiW caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad & _)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Yfo withdraw_name a s YiW caller operand Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Lemma YlOC {F}(s caller:state 64 F)bo arr pl rows n bs cell:
mapped s ->lreach Ygg s YiW caller ->
Ya s(strlit "pl")pl ->YbO s bo arr pl rows n bs cell ->
YbSC caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq YiW(Seq panLang.Skip request_site)).
destruct(YcFF s caller YUc(Seq panLang.Skip wsite)eq_refl R)as(u & Run & Rest).
destruct(YcFF u caller panLang.Skip wsite eq_refl Rest)as(v & Sk & Last);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad & _)|[Left|(post & Do & Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & <-)|(q & m & Edge & _)];[|inversion Edge].
apply(Yfjg caller bo arr pl rows n bs cell).
+ exact(eq_trans(YeV(strlit "pl")(YUc,s)eq_refl _ _ Run(or_introl eq_refl))Pl).
+ exact(YhFV s caller bo arr pl rows n bs cell M Run State).
- pose proof(Yfo withdraw_name _ _ _ _ operand Right(conj eq_refl eq_refl))as Bad.
change(List.In(operand:list(exp 64)) [])in Bad;contradiction.
Qed.

Theorem Yh7P {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->
(forall en last v,reached QG.entry_call start Yar en ->evaluate(Yar,en)=(Some(panSem.Return v),last) ->
YbO en bo arr pl rows n bs cell ->YbO last bo arr pl rows n bs cell) ->
reached QG.entry_call start(Seq YeU Ygg)entry ->lreach(Seq YeU Ygg)entry YiW caller ->
Ya entry(strlit "pl")pl ->YbO entry bo arr pl rows n bs cell ->YbSC caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(YcFF entry caller YeU Ygg eq_refl R)as(fin & Run & Tail).
assert(Loop:reached QG.entry_call start YeU entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached QG.entry_call start Ygg fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(YlOC fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End)Tail).
- exact(eq_trans(YeV(strlit "pl")(YeU,entry)eq_refl _ _ Run(or_introl eq_refl))Pl).
- refine(YlA4 start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _)Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End QdsB.

Module QdsC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qb7 Qrg QW0 QeC Qwp QrZ QmI Qb0 Qam Qcw QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaN Qai QaW Qey Qck QdT QaS QtO Qd2 Qc4 Qpv Qac QPr Qbs Qav Qc0 Qbi Qdh Qej Qdm Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import QdsB QG6 Qd9 Qa3.
Theorem Yhzg {F}(start s caller:state 64 F)bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->
(forall en last v,reached QG.entry_call start Yar en ->
evaluate(Yar,en)=(Some(panSem.Return v),last) ->
YbO en bo arr pl rows n bs cell ->YbO last bo arr pl rows n bs cell) ->
reached QG.entry_call start Yib s ->lreach Yib s YiW caller ->
Ya s(strlit "pl")pl ->YbO s bo arr pl rows n bs cell ->
YbSC caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcFF s caller panLang.Skip _ eq_refl R)as(u & SkipRun & Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as <-.
assert(Root1:reached QG.entry_call start(Seq Qc1.fresh_tx_call(Seq YvQ YE5))s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(YcFF s caller Qc1.fresh_tx_call(Seq YvQ YE5)eq_refl Ru)as(v & Fresh & Rv).
assert(Root2:reached QG.entry_call start(Seq YvQ YE5)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(YaBh start s v 0 bo arr pl rows n bs cell M B U P
(N.le_0_l _)FreshAt Fresh Catalog)as PostFresh.
destruct(YcFF v caller YvQ YE5 eq_refl Rv)as(t & Anc & Rt).
assert(Root:reached QG.entry_call start YE5 t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(Yeyw v t bo arr pl rows n bs cell(path_mapped _ _ _ _ M Root2)Anc PostFresh)as Ct.
assert(Plt:Ya t(strlit "pl")pl).
{ unfold Ya in *.
pose proof(YeV(strlit "pl")(YvQ,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(YeV(strlit "pl")(Qc1.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }

destruct(lreach_first _ _ _ _ Rt)as[(Bad & _)|(q & m & E & Next)];[discriminate Bad|].
change YE5 with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YeU Ygg)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad & _)|(q & m & E2 & Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in * end.
assert(LoopAt:reached QG.entry_call start(Seq YeU Ygg)entry)
by(eapply reached_child;[eapply reached_child;[exact Root|apply YwQ;exact E]|apply YwQ;exact E2]).
assert(Loop:reached QG.entry_call start YeU entry)
by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:Ya entry(strlit "pl")pl)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(YyQ t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(Yh7P start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End QdsC.

Module QcGq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Theorem YeAy input ctxt s0 k b sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl /\
w2n YF<=w2n cell /\w2n cell+8<=w2n bs /\YbO b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(Yn _ _ _ _ _ _ At Body)as Sys.
destruct(YetQ input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YfZ start b b'(proj1 M)At At')as <-.
destruct(YcUf input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)
as(b0 & top & ws & lo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(YfZ start b b0(proj1 M)At Site)as <-.
pose proof Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _).
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
rewrite B in Base;injection Base as <-.
pose proof O as(Before & _).
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmH input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(YyQ first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows /\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QcGq.

Module QdsD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import QW0 Qbnl QdsA QdsC QcGq Qa3 QrZ Qej Qdh Qah Qmd Qb0 Qck QaS.
Import Qam Qax Qad.
Theorem YhWk input ctxt s0 k b caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->lreach YaW b YiW caller ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
(forall bo arr pl rows n bs cell t,evaluate(Yk3,b)=(None,t) ->YbOy YaW b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO b bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yke s ->evaluate(Yhl,s)=(None,t) ->YbOy QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yar s ->
evaluate(Yar,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell) ->
forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->YbSC caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(YhIf start b caller M Outer Path)
as(a & h & v & RunBeacon & (first & end1 & rv & First & Frame1 & Run1 & Exit1) & L1 & At & HAt & Mem & Gl & Dom & Byte & Pl0 & RunHistory & (second & end2 & ret & Second & Frame2 & Run2 & Exit2) & L2 & Last & Visit).
destruct(Yd5A YaW b b caller Yk9 YqL(proj1 Mb)(reached_root _ _)Path)
as(a' & LocalRun & Returned & _).
change(evaluate(Yk3,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as <-.
pose proof Returned as(f & z & r & LocalFirst & _).
destruct(YeAy input ctxt s0 k b f D Outer LocalFirst U P)
as(bo & arr & pl & rows & n & bs & ws & Wb & Pl & Front & Before & Cb).
assert(Stable:keeps_key(strlit "ws")Ynx YaW=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mb)Stable(Yac _ _ _ _ Path))),Wb in Ws;injection Ws as <-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h0 & key & log & owner & tab & Ha & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H;unfold Yo in H,Ha;rewrite H in Ha,Alloc;injection Alloc as <-.
assert(Ch:YbO h bo arr pl rows n bs ws).
{ apply(Ycwp a h bo arr pl rows n bs ws hp hp(path_mapped _ _ _ _ M At)H
ltac:(unfold Yo;now rewrite Gl) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory(ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2))))))Wb Pl Before Ch)as Cv.
apply(Yhzg start v caller bo arr pl rows n bs ws M(Yad _ _ _ D)U P(fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before)Last Visit).
- unfold Ya in *;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End QdsD.

Module Qx5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau.
Import Qbc6 Qbjv QN8 Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Import QNy QcDM QaTI QeY Qei.
Import QeP QcYL Q5s Qaz.
Import QcsY QcGl QdC QUj QrZ Qai Qaq.
Import Qau9 QcrS QCp QcGm QbR QET Qb94 Qcs Qan QdP QdZ Qiw QY Qgh.
Import Qej Qdh QwD QdsD QcGq QW0 Qbnl Qdm Qah Qmd Qck QgF Qba Qc8 QkF QtE Qb7 Qam.
Definition Yfje {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell t,evaluate(Yk3,b)=(None,t) ->YbOy YaW b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO b bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yke s ->evaluate(Yhl,s)=(None,t) ->YbOy QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yar s ->
evaluate(Yar,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell).
Definition YgMp {F}(start:state 64 F):=forall b u,
reached QG.entry_call start YaW b ->lreach YaW b YiW u ->
exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\YbSC u cell.

Theorem Yi4d input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
(forall b,reached QG.entry_call start YaW b ->Yfje start b) ->
YgMp start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YN _ _ C _ _ Outer)as Cb.
destruct(Yd5A YaW b b u Yk9 YqL Cb(reached_root _ _)Path)
as(a & LocalRun & (f & z & r & First & _) & _).
destruct(YeAy input ctxt s0 k b f D Outer First U P)
as(bo & arr & pl & rows & n & bs & ws & Wb & _).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _ Cb
(eq_refl:keeps_key(strlit "ws")Ynx YaW=true)(Yac _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon[Hist Tx]];exists ws;split;[exact Wu|].
exact(YhWk input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.








Theorem YlaY input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YaW b ->YgMp start ->
YlA YaW b(YiJ start)YTH ->
YlA YaW b(YiJ start)YagU.
Proof.
intros D start U P Outer Cats Other;apply(YhV5 input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell & Name' & Cat);rewrite Name in Name';now injection Name' as <-.
Qed.
End Qx5.

Module QagO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Import QQy Qrq Qbh Qvf QdX QbXv.
Import Qj6 Qpp QSV Ql3 Qh1 Qgf.
Import QbGk QBl QUY QLs Qni Qqr QjF.

Import Qa1 Qca Qkf Qia QpG Qgw Qeq QB3 QeN QiY.

Lemma Ygug {F}(origin s:state 64 F)ev rec site f args cost:
Yrh f=Some cost ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->YJ site f args ->
forall p ls rt r z,YOH origin s ev rec /\YdV origin s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
YOH origin z ev rec /\YdV origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z(Live & Watch)Entry Body Good.
split;[exact(YbKQ origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a(Observe & Other);rewrite <-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y8i ev rec a Gap Observe)as Away.
pose proof Entry as(vs & Args & Look & _);set(en:=set_locals ls(dec_clock s))in *.
unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QB3.YEh Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+ destruct(YBw en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp v Ev Read Body)as(_ & _ & Cells).
exact(Cells a(YSA ev a 16 Away Roof ltac:(lia))).
+ exact(f_equal(fun d=>fst d a)(YNo en z tag ex(proj1 M)Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(proj2(Ywr en z ev v(proj1 M)Ev ltac:(lia)Body)).
unfold Yasi in Away;lia.
Qed.
End QagO.

Module Q8x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Import QQy Qrq Qbh Qvf QdX QbXv.
Import Qj6 Qpp QSV Ql3 Qh1 Qgf.
Import QbGk QBl QUY QLs Qni Qqr QjF.

Import Qkf Qeq QB3 QeN QiY.


Import QagO Qjf Qgw Qia QpG Qp2 Qb8 QUr Qpf QbA QuN Qa1 Qdi Qca QBw QCr QbE.

Lemma Yguf {F}(s:state 64 F)ev rec f args cost p ls rt r z:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
YtW s ev rec ->YtW z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs & Args & Look & _).
set(en:=set_locals ls(dec_clock s))in *;unfold Yrh in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QB3.YEh Look)as ->.
exact(YgD1 en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr en z ev v(proj1 M)Ev ltac:(lia)Run)as(G & Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yq by lia;lia).
destruct Bank as(base & cap & top & B & C & T & Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.

Lemma YatK {F}(s t:state 64 F)ev rec(b:word 8):
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ybh s ev 16<Ytd(w2w b) ->eval s Yan=Some(ValWord(w2w b)) ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros M Fr Gap(St & Bank & Record)Short Fetch Run;apply(Y3o s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=YaY s(w2w b))in *.
set(P:=fun x:state 64 F=>(YOH s x ev rec /\YdV s x ev rec) /\YtW x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live & Watch) & B);split;[split;[exact(Yaps s x y ev rec Eq Live)|]|exact(Yal6 x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(Yby6 ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live & B)Entry Call Good;split.
- exact(Ygug s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yguf x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live & _) & Watch) & B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e & c & E & C & Fe & Low & G & Old).
unfold YD in E;rewrite(proj1 St)in E;injection E as <-;rewrite(proj1(proj2 St))in C;injection C as <-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yj z rec i=Yj s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Y8;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yj z rec 48));
change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yj z rec 56));rewrite !W by lia;exact Old.
Qed.
End Q8x.
