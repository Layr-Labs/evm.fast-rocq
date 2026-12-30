From Candidate Require Import ProofBatch0054 ProofBatch0076 ProofBatch0009 ProofBatch0000 ProofBatch0037 ProofBatch0077 ProofBatch0022 ProofBatch0074 ProofBatch0027 ProofBatch0026 ProofBatch0023 ProofBatch0014 ProofBatch0005 ProofBatch0120 ProofBatch0015 ProofBatch0057 ProofBatch0124 ProofBatch0084 ProofBatch0089 ProofBatch0103 ProofBatch0043 ProofBatch0047 ProofBatch0051 ProofBatch0073 ProofBatch0067 ProofBatch0075 ProofBatch0055 ProofBatch0070 ProofBatch0018 ProofBatch0039 ProofBatch0035 ProofBatch0106 ProofBatch0045 ProofBatch0069 ProofBatch0013 ProofBatch0093 ProofBatch0044 ProofBatch0042 ProofBatch0065 ProofBatch0053 ProofBatch0119 ProofBatch0049 ProofBatch0117 ProofBatch0001 ProofBatch0024 ProofBatch0046 ProofBatch0016 ProofBatch0059 ProofBatch0004 ProofBatch0060 ProofBatch0068 ProofBatch0111 ProofBatch0078 ProofBatch0006 ProofBatch0038 ProofBatch0012 ProofBatch0030 ProofBatch0056 ProofBatch0058 ProofBatch0028 ProofBatch0061 ProofBatch0062 ProofBatch0041 ProofBatch0072 ProofBatch0052 ProofBatch0095 ProofBatch0020 ProofBatch0071 ProofBatch0083 ProofBatch0105 ProofBatch0090 ProofBatch0011 ProofBatch0036 ProofBatch0063 ProofBatch0079 ProofBatch0025 ProofBatch0034 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0094 ProofBatch0114 ProofBatch0066 ProofBatch0116 ProofBatch0118 ProofBatch0003 ProofBatch0007 ProofBatch0064 ProofBatch0019 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0113 ProofBatch0080 ProofBatch0104 ProofBatch0112 ProofBatch0088.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.

Module QHW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaA QgD Qas QY QT QJX QU QbfX QbC QbF QhX QbK QQ Qbt Qab QJ Qac QdFp QaC8 QbSC QQ5 Qic Q4L QhK Qaa QaR QG QcC.
Open Scope N_scope.

Import alignment.
Definition YbyP {F}(x:state 64 F)msg(base:word 64->N->Prop):=
exists key,Yj x msg 16=Word key /\aligned 3 key /\base key 24.

Lemma Yg35 {F}(x y:state 64 F)msg base:
Yj y msg 16=Yj x msg 16 ->YbyP x msg base ->YbyP y msg base.
Proof. intros E(key & Cell & Al);exists key;now rewrite E. Qed.

Import Qiv.
Definition Yo9 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists world kb X,YiP s bs pl rows n bo arr tx log buf msg fence first world kb X.

Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YgCl msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
((child=Yh guestFn_account_deployable /\seed en packet stop) \/ (child=Yh guestFn_process_create_message /\Ya en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid ->Yau en ->YbyP en msg base ->
Yo9 en bs pl rows n bo arr tx log buf msg fence first ->
Yau mid /\(child=Yh guestFn_account_deployable ->YbyP mid msg base /\Yo9 mid bs pl rows n bo arr tx log buf msg fence first).

Theorem YgCq msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,Yl t=Yl s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->Ybd start ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YgCl msg tx log buf dir floor fence first base watch seed bridge ->
YbEV start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,QJ.entry_call route(strlit "account_deployable")YI9(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->
YbyP route msg base ->Yo9 route bs pl rows n bo arr tx log buf msg fence first ->
(forall a b:state 64 F,Yl b=Yl a ->Yo9 a bs pl rows n bo arr tx log buf msg fence first ->Yo9 b bs pl rows n bo arr tx log buf msg fence first) ->registered route ->registered last /\(Yau route ->Yau last) /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Links Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Align Bag0 BagFrame Init.
set(P:=fun s:state 64 F=>registered s /\(Yau route ->Yau s) /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T & L & W);split;[exact(YfV u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
split;[intro X;exact(Yb8 u v E(L X))|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|split;[auto|reflexivity]]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdI route create_branch route).
{ rewrite(proj2 Ytt);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Ybp3 route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable /\seed en packet stop) \/(p=Yh guestFn_process_create_message /\Ya en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->
(Yau route ->YbyP en msg base /\Yo9 en bs pl rows n bo arr tx log buf msg fence first) ->
(p=Yh guestFn_account_deployable ->bridge mid packet stop /\(Yau route ->YbyP mid msg base /\Yo9 mid bs pl rows n bo arr tx log buf msg fence first)) /\P mid).
{ intros p en mid v Kind To Ev T(Reg & L & W)Al.
assert(ChildOrigin:wrapper_packet_origin start lower p en msg packet).
{ destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ At To)))))))). }
destruct(Calls en mid p v packet stop Kind
ChildOrigin
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next & R & K).
pose proof(fun X=>Links en mid p v packet stop Kind ChildOrigin
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg R(L X) (proj1(Al X))(proj2(Al X)))as Pair.
split;[intro E;split;[exact(Next E)|intro X;exact(proj2(Pair X)E)]|].
split;[exact R|split;[intro X;exact(proj1(Pair X))|]].
intros a A;exact(eq_trans(K a A)(W a A)). }
change(P last).
refine(YdpS route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Ydpp route packet P Fr Mr Out(fun s=>bridge s packet stop /\(Yau route ->YbyP s msg base /\Yo9 s bs pl rows n bo arr tx log buf msg fence first))mid r
(fun u v E H=>conj(FrameBridge u v packet stop E(proj1 H))
(fun X=>conj(Yg35 u v msg base(f_equal(fun z=>Yj z msg 16)E) (proj1(proj2 H X)))(BagFrame u v E(proj2(proj2 H X)))))Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live(fun _=>conj Align(BagFrame route en eq_refl Bag0)))as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(YsF _ en z _(strlit "evm_empty")
(Yqg _ _ _ _ _(Yn _ _ _ _ _ _ Outer To)Empty)Ex).
+ intros en z v To Ex T Name(Next & Al)Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live Al)).
+ intros en z v To Output E Ex((Tables & Catalog) & L & W).
destruct(YeiP en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|split].
* intro X;exact(Yj7I en z packet v bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Ex(L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
- intros post To Ex Output((Tables & Catalog) & L & W).
destruct(Yd6d post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia)
(path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|split].
* intro X;exact(YgCN post last packet _ bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output Room Tables Ex(L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
Qed.

End Creation.
End QHW.

Module Qno.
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
Import QaA QYI QlV QcH Qh0 QfR Qas QY QdI QaD QgK QK9 QHW QcP QaR Qaq Qar Qaz QrE.
Open Scope N_scope.

Definition YmE {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists ws item,
YsB bs tx msg item /\Yb7 s ws bs /\YaA s ws item /\
(forall c k,YV item c k ->YS log YH c k) /\
YZ s bs tx msg fence first
(Yma ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).

Lemma Ybpm {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop):
YaR s bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n log+YH<=w2n tx ->
Ybt s log ->storage_before s tx fence ->YyP s tx log ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
Yo9 s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal(ws & item & Loc & Placed & Cache & Gap & Group).
assert(Active:YcR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h & o & f & w & Ptr & A & Cap & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & (Ready & Pair) & ND & Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R & Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(Yh5R s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)
as(address & Rows).
pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Room & _).
assert(Apart:Yamg ws item bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YS;[lia|].
destruct(Loc b len Seg)as([Low|High] & _);lia. }
 
exists ws,(YE bs),(fun _ _=>False);split.
- exact(Yd8 s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+ refine(YNO s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YS in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End Qno.

Module QcLE.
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
Import QaA Qbx Qas Qb5 QD2 Qbn QcP QaR Qar Qcb QD6.
Open Scope N_scope.

 
Lemma YjG1 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns extra pl0 rows0 n0 bo0 arr0 buf0:
Ycs bs pl0 rows0 n0 bo0 arr0 tx log buf0 extra s ->
(forall b len,extra b len ->w2n b+len<=w2n msg) ->
YaR s bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YLR s msg fence first ->
YZ s bs tx msg fence first(fun b len=>
YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len).
Proof.
intros((hp0 & o & f & H0 & _ & _ & _ & _ & _ & _ & B0 & T0 & _ & Old & _) & Ext & Apart)End(hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds)Sub(h & wm & _ & _ & _ & _ & _ & _ & B & G & _ & Floor).
assert(Eq:warm=wm).
{ refine(Yt9 s hp h msg _ warm wm W B _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 G r I)). }
subst wm.
 
assert(EO:old=o).
{ refine(Yt9 s hp hp0 bs _ old o Bl B0 _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(proj1(proj1 Old r(in_or_app _ _ _(or_introl I)))). }
assert(EF:fresh=f).
{ refine(Yt9 s hp hp0 tx _ fresh f Tx T0 _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(proj1(proj1 Old r(in_or_app _ _ _(or_intror I)))). }
subst o f.
apply YAW.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(Ready & Away).
split;[exact Ready|].
intros b len c k[R|X]Seg;[exact(Away b len c k(Sub b len R)Seg)|].
apply in_app_or in I as[L|R];[exact(Apart hp0 old fresh H0 B0 T0 Old r L b len c k X Seg)|].
specialize(Floor r R);specialize(End b len X).
pose proof(proj1(Yc1 s hp r c k Ready Seg));left;lia.
- intros b len[I|X];[exact(Bounds b len(Sub b len I))|exact(Ext hp H b len X)].
Qed.
End QcLE.

Module QRP.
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
Import HostMemory.
Import QaA QgJ QcH Qh0 QbDn Qci Qas QaFA Qkg Qah QEz QX5 Qan Qbu QaD QaaC QaM QQ Qdc QD2 QHU QlC Qn0 Qaf QJ QLS Qno QcLE QcP Qa8 QN Qaq Qar QG QOe Qaz Qad QD6 QcX.
Open Scope N_scope.
Local Definition warm_cut:=before_mark Yov Yeo.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qdc.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma Yhoh:
List.forallb(Qah.entry_ok(strlit "ws")warm_member)(functions guestAst)=true /\
keeps_key(strlit "ws")warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Lemma Yhoi {F}(e site:state 64 F):
code e=Yi ->caller_path Yov Ydd site Yeo e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(YfW _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(Yao _ _(proj1 Yhoh)(warm_cut,e)C(proj2 Yhoh)_ t Run).
Qed.

Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=
exists world item,w2n YF<=w2n world /\YbR e tx world item /\
Yb7 e world bs /\
(forall c k,YV item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YS log YH c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
Ycs bs pl rows n bo arr tx log buf(YnD world item)e.

Lemma YaiA {F}(start site e:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first owns pl0 rows0 n0 bo0 arr0 buf0:
mapped start ->Y7b start site e lower ->w2n YF<=w2n bs ->
YaR site bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YLR site msg fence first ->
admission_cache e bs pl0 rows0 n0 bo0 arr0 tx log buf0 ->
YmE site bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M(pre & mid & Root & Fresh & ToE & Path & Time & Heap & Fr & Keep)Base Tables Sub Warm
(world & item & Low & Cache & Place & Gap & Layout).
assert(R:reached QG.entry_call start(YdF false)mid).
{ rewrite Ya02 in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
pose proof(YN _ _(YN _ _(proj1 M)_ _ R)_ _(cut_path_reaches _ _ _ _ _ ToE))as Code.
assert(First:first_before YeW Yov(YdF false)=Some Yeo)
by(vm_compute;reflexivity).
destruct(Yzh YeW Yov _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(YY8 _ _ _ _ _ _ Head ToE)as ->.
destruct Fr as((h & t & H & T & Growth) & _ & Dom & Byte & Globals).
pose proof Tables as(top & _ & _ & _ & Ptr & Al & Cap & _ & TF & FM & _ & _ & _ & Ts & _).
unfold Yo in T;rewrite Ptr in T;injection T as <-.
pose proof(Globals(strlit "ts")(or_introl eq_refl))as Gt.
specialize(Heap tx ltac:(now rewrite <-Gt)h H).
assert(Before:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low).
pose proof(Ykw e tx world item Before Cache)as Fit.
specialize Keep with(h:=h).
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a).
{ intros a L U;exact(Keep a H ltac:(lia)U). }
exists world,item;split;[|split;[|split;[|split]]].
- intros c k S;pose proof(Fit c k(or_intror S))as(_ & _ & B).
split;[exact(proj1(Gap c k S))|split;right;lia].
- apply(placed_cache_frame e site tx world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- exists top;refine(conj Ptr(conj Al(conj Cap(conj Before _)))).
refine(Yh4 e site tx top world item Cache ltac:(lia) (Yhoi e site Code Tail)Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold YA in Cell;[|lia].
destruct Seg as[(-> & _)|S];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(Ytb _ _ _ Ready _ _ S);lia.
- intros c k S;exact(proj1(proj2(Gap c k S))).
- refine(YjG1 site bs pl rows n bo arr tx log buf msg fence first owns(YnD world item)pl0 rows0 n0 bo0 arr0 buf0
_ _ Tables Sub Warm).
+ refine(YYc e site bs pl0 rows0 n0 bo0 arr0 tx log buf0 _ h top Layout _ H Ptr(proj1 Growth)Dom Byte Old).
exact(Yab5 e site bs pl0 rows0 n0 bo0 arr0 tx log _ h top(proj1 Layout)H Ptr Al Growth
(Globals _(or_intror(or_introl eq_refl)))Gt Dom Byte Old).
+ intros b len S;pose proof(Fit b len S)as(_ & _ & B);lia.
Qed.
End QRP.

Module QcLF.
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
Import HostMemory.
Import SourceSemantics.
Import QcH Qh0 QY Qan QaD QD2 Qbn QRP Qaq Qar Qaz Qad QcX.
Open Scope N_scope.

 
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:
w2n YF<=w2n world ->YbR s tx world item ->
Yb7 s world bs ->
(forall c k,YV item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YS log YH c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
Ycs bs pl rows n bo arr tx log buf regions s ->
(forall c k,YV item c k ->w2n(YE bs)+64<=w2n c ->regions c k) ->
admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Low Cache Placed Gap(Active & _ & Apart)High.
exists world,item;refine(conj Low(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(Ykw s tx world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L & Size & End).
destruct Active as(top & _ & _ & Ptr & _ & _ & _ & Bound & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L & _).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)]. }
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_ & Away).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End QcLF.

Module Qb4I.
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
Import HostMemory.
Import SourceSemantics.
Import QcH Qh0 QY Qan QaD QD2 Qbn QRP Qaq Qar Qaz Qad QcX.
Import QcLF Qos QlC.
Open Scope N_scope.

 
Definition YaL8(bs world:word 64)item(base:word 64->N->Prop)b len:=
base b len \/ (b=world /\len=w2n bs-w2n world) \/
(YV item b len /\w2n(YE bs)+64<=w2n b).

Lemma YceX {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item base:
YbR s tx world item ->Yb7 s world bs ->
Ycs bs pl rows n bo arr tx log buf(YnD world item)s ->
Ycs bs pl rows n bo arr tx log buf base s ->
Ycs bs pl rows n bo arr tx log buf(YaL8 bs world item base)s.
Proof.
intros(_ & (_ & Slot) & _ & Room & _) (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _)
(_ & Ext & Apart) (Active & Size & Sep).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split;[exact Active|split].
- intros h H b len[B|[(-> & ->)|(Seg & _)]];[exact(Size h H b len B)| |exact(Ext h H b len(or_intror Seg))].
destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
destruct Active as(top & _ & _ & Ptr & _ & _ & Start & End & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k[B|[(-> & ->)|(Seg & _)]]Sg.
+ exact(Sep h old fresh H Bl Tx Group r I b len c k B Sg).
+ destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)c k).
{ apply(proj2(proj1 Group r I));[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
+ exact(Apart h old fresh H Bl Tx Group r I b len c k(or_intror Seg)Sg).
Qed.

Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:
w2n YF<=w2n world ->w2n bs<=w2n log ->
YbR s tx world item ->Yb7 s world bs ->
(forall c k,YV item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YS log YH c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
Ycs bs pl rows n bo arr tx log buf(YaL8 bs world item base)t ->
(forall b len a,YaL8 bs world item base b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a) ->
admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world(w2n bs-w2n world)a);[right;left;auto|unfold YA;lia|lia]. }
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Low _ _ Gap Layout _).
- refine(Yh4 s t tx tx world item Cache(N.le_refl _)Name Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
+ apply Older;unfold YA in Cell;lia.
+ destruct(Gap b len Seg)as([Early|Late] & Sep & _).
* pose proof(Ytb _ _ _ Ready _ _ Seg).
apply Older;unfold YA in Cell;lia.
* apply(Keep b len a);[right;right;auto|exact Cell|unfold YS in Sep;unfold YA in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End Qb4I.

Module QbuK.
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
Import QcH QbDn QbR Qem QT Qah QU QX5 Qan Qdj QQ Qcs Qdc QD2 Q7U Q5Q QQA QDw Qai QlC Qaf QJ Qcn Qag QRP Qb4I Qaa QN QG Qaz.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Yba start world) /\
admission_cache s bs pl rows n bo arr tx log buf.

Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:
mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan(Work & world & item & Low & Cache & Place & Gap & Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj Low(conj _(conj _(conj Gap _)))).
- refine(Yh4 s t tx tx world item Cache(N.le_refl _)_ Dom Byte _).
+ now rewrite Gl.
+ intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.

Local Definition read_cut:=Yh guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qdc.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Lemma YdPv:
List.forallb(Qah.entry_ok(strlit "ws")read_member)(functions guestAst)=true /\
keeps_key(strlit "ws")read_member read_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value(base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out read_cut s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->
query_owned base key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & _ & w & K & Bound).
pose proof Nib as AtNib.
rewrite(YkW input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(YcA start))YaD=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as <-.
set(regions:=YaL8 bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b /\w2n YF<=w2n b).
{ pose proof Cache as(_ & _ & _ & Room & Ready).
intros b len[B|[(-> & _)|(Seg & _)]];[specialize(High b len B);lia|lia|].
pose proof(Ytb _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
pose proof(Yn _ _ _ _ _ _ Out Here)as At.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as Cs.
pose proof(Yao _ _(proj1 YdPv)(read_cut,s)Cs(proj2 YdPv)_ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia)ltac:(lia)Cover Cell Buf Code U P
(YceX s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
Scan Query Name Run Time)as(Lt & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Low Log Cache Place Gap Gl Dom Byte Lt
(fun b len a R W _=>Keep b len a R W)).
Qed.
End QbuK.

Module Q1T.
Import Qh0 Qan Qih.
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
Import Qck3 Qawd Qkg QSN Qau QEz Qiu Qame Qaj QaN QaM QQ Q5p QakZ QYv Qab Qai Qn0 Qc1 QJ Qaa QN QG QOe QcG Qad Qam Qbl Qtm QcC.
Import Qc6d QbuK QRP QcH Qos QcX QlC Qcn QaD Qag QbX Qas Qaz QY QQL QD2 Qaq Qar Qbg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,Yba start world /\
YbR m tx world item /\Yb7 m world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycs bs pl rows n bo arr tx log buf(YnD world item)m) ->
caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo e YfP p ->
lower<=clock p ->Yau p ->
forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')
as(world & item & Work & Cache & Place & GapC & Layout).
destruct Index as(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap).
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.

rewrite J' in Journal;injection Journal as <-;rewrite B' in Name;injection Name as <-.
pose proof Group' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T' & _).
pose proof Group as(h & _ & _ & H & _ & _ & _ & TxFit & _ & T & _).
rewrite T' in T;injection T as <-.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words & Move).

pose proof Work as(Sponge & _ & (digits & HpD & Dig) & _).
assert(Digits:Yho start world).
{ intros w Hw;unfold Yo in HpD,Hw;rewrite HpD in Hw;injection Hw as <-;exact Dig. }
destruct(YgPx input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)
as(Gl & Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0 & _ & _ & H0 & _ & _ & _ & TxKey & _).
unfold Yo in H0;rewrite Hp in H0;injection H0 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(YbN _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)). }
pose proof Cache as(Bind & (_ & Slot) & _ & Room & Ready).
pose proof Place as(loCache & hiCache & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as <-;exact Work.
- exists world,item;split;[exact Sponge|split;[|split;[|split]]].
+ refine(Yh4 m p tx' tx' world item Cache(N.le_refl _)Gl Dom Byte _).
pose proof(Ykw m tx' world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Sponge)Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_ & _ & Top).
destruct S as[(-> & ->)|Seg];unfold YA in W.
* apply Older;lia.
* pose proof(Ytb _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+ exists loCache,hiCache;split;[exact Min|].
apply(Yrp m p world bs loCache hiCache(Yv item)Forest Eq Room).
intros x L U0;apply Older;lia.
+ intros b len Seg;destruct(GapC b len Seg)as(L & J & _ & Sides);exact(conj L(conj J Sides)).
+ destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia)ltac:(lia)
(Move _ Layout)C)as(_ & _ & (Active & Size & Apart) & _).
split;[exact Active|split].
* intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
* intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Q1T.

Module QvC.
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
Import Qawd QcH Qh0 QbDn Qbb Qkg Qah Qau QX5 Qan QI9 Qb5 Qaj QaN QaD QQ Qdc Qa9 Qai Qaf Qc1 QJ Qcn Q1T QN Qaq Qar QG Qaz QdD QjX Qad QaT Qcb Qae QcX.
Open Scope N_scope.

Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qdc.callees Qc1.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Lemma YaHo:
List.forallb(Qah.entry_ok(strlit "ws")fresh_member)(functions guestAst)=true /\
keeps_key(strlit "ws")fresh_member Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Definition prior_cache(start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=
exists hp world item old,Yo pre hp /\Yba start world /\
YbR pre hp world item /\Yb7 pre world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(YaP pre bs)(block_rows++[YaC])old /\
YdC pre hp(YnD world item)old.




Import QD2 Qas QbX.
Lemma prior_cache_allocate(start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
lower<=clock pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
prior_cache start pre bs bo arr log ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,Yba start world /\
YbR m tx world item /\Yb7 m world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycs bs pl rows n bo arr tx log buf(YnD world item)m.

Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp & world & item & old & H & Work & Cache & Place & Gap & Bl & Group).
destruct(YtK start pre m lower M Base At U P Time Fresh)as(tx0 & Ptr & T & (_ & Dom & Byte & Words)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Active as(_ & _ & _ & _ & _ & _ & Bt & _ & _ & T0 & _).
rewrite T in T0;injection T0 as <-.
destruct(YMe start pre m M Base At Fresh)as(addr & stop & Lo & Next & T1 & Q & Al & Span & Tables).
rewrite T in T1;injection T1 as <-.
pose proof Work as(Low & _).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low).
pose proof(Ykw pre hp world item Min Cache)as Fit.
pose proof(Yao _ _(proj1 YaHo)(Qc1.fresh_tx_call,pre)
(YN _ _(proj1 M)_ _ At)(proj2 YaHo)_ m Fresh)as Gl.
exists world,item;split;[exact Work|split;[|split;[|split;[exact Gap|]]]].
- refine(Yh4 pre m hp hp world item Cache(N.le_refl _)Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L & _ & Top);unfold YA in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+ intros h Hh b len R;destruct(Fit _ _ R)as(L & Size & Top).
unfold Yo in Hh;rewrite Q in Hh;injection Hh as <-;lia.
+ intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
pose proof(Ybn8 pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_ & _ & Wtop).
destruct(YaJQ m hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh & Slots & Layout).
pose proof(YbYM pre m hp stop _ old fresh Group
(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia)ltac:(lia)Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(Yt9 m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_introl I)))). }
assert(Ef:fs=fresh).
{ refine(Yt9 m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_intror I)))). }
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End QvC.

Module QeW.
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
Import Qawd QcH Qh0 Qbb Qkg QY Qmu Qau Qan Qaj QaN QQ Qsf Qa9 QqA Qai Qbn Qcn QvC QN Qaq Qar QG Qad Qawu QcX.
Import Qn7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YdZ(start pre:state 64 HostMemory.HostMemory) (bs arr:word 64):=
exists hp world item,Yo pre hp /\Yba start world /\
YbR pre hp world item /\Yb7 pre world bs /\
forall b len,YV item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\
YtS pre bs(fun old=>forall r,List.In r old ->
forall c k,YV r c k ->YS b len c k)).

Definition Yfn1(start e:state 64 HostMemory.HostMemory)lower:=
forall pre m first bs pl rows n bo arr ws cells,
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
YdZ start pre bs arr.

Import QT QbR Qb7 Q2S QJ.

 
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq init ->reached Yaq init p pre ->
YbO pre bo arr pl rows n bs cell ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YdZ start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J(hp & world & item & H & Work & Cache & Place & Gap).
destruct Cat as((B & _) & (idx & Journal) & Indexed & top & directory & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & Code & _).
destruct Journal as(_ & key & log0 & _ & _ & _ & K & J0 & _ & _ & Before & End & After & _).
rewrite J in J0;injection J0 as <-.
destruct Indexed as(hp0 & log0 & buf & old & r0 & H0 & J0 & _ & _ & _ & _ & Bl & Group & _).
unfold Yo in H0;rewrite H in H0;injection H0 as <-.
pose proof(YuZ input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj Work(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold YS;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low & _).
pose proof(Ykw pre hp world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache b len Region)as(L & _).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold YB9,Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+ destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+ destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl(fun q InQ=>proj1(proj1 Group q InQ))r I c size Sg)].
Qed.

Theorem Yltr input ctxt s0 k sys lower bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YbO sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
YdZ start sys bs arr ->prior_cache start sys bs bo arr log.
Proof.
intros D start U P At Time Cat J Cache.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YTw _ _ start sys lower system_after_record M(Yad _ _ _ D)U P At Time)
as(other & init & Bo & Init & Ptr0 & To).
exact(catalog_entry_prior input ctxt s0 k init _ sys bs bo arr pl rows n cell log D Init To Cat J Cache).
Qed.
End QeW.

Module QsX.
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
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Lemma YdYm(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
YbO s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Y42 s t hp bs ->YdZ start s bs arr ->YdZ start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h & world & item & Ptr & Work & Cache & Place & Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(Ykw s hp world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yh4 s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold Yo in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(YdYn s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Theorem YhB7(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
mapped s ->evaluate(YvQ,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->YdZ start s bs arr ->YdZ start t bs arr.
Proof.
intros M Run C Before Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold Yo in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(YW7 en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
refine(YdYm start s(set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _(N.le_refl _)Dom Byte _ _ Sep).
- unfold Yo;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem YiR3(start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->
YdZ start s bs arr ->YdZ start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(YtK start s t lower M B At U P Time Run)as(h & H & Tx & _ & Dom & Byte & Older).
destruct(YMe start s t M B At Run)as(owner & stop & _ & _ & T & Ptr & _ & Cap & _).
rewrite Tx in T;injection T as <-.
refine(YdYm start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia)Dom Byte _ _ Cache).
- exact(Yao _ _(proj1 YaHo)(Qc1.fresh_tx_call,s)
(YN _ _(proj1 M)_ _ At)(proj2 YaHo)_ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End QsX.

Module Qc6M.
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
Import QgJ Q4A.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qbb.
Import QKh.
Import Qii Qmy Qa9.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.

Import QbX Qb5 Qbn Qcb Qeu Qng QQ0 Qan Qg6 Qb7.

Import QcC QPk QgA.
Import Qf8 Qaz.
Lemma Yg2H {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds)Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(YaO s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YS in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma Yg2A {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
(exists hp stop,Yo s hp /\Yo t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group BoLo ArrLo(hp & stop & H & P & Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(Yg2H s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Yg2H s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qc6M.

Module Qcwp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Local Abbreviation body:=(Yh guestFn_get_code).


Import Q1u Qadd QgD Qc6M Qcsj QcC.
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycs bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Yh5p(s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
Yau s ->Yau t.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,extra b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YA;rewrite(Ynn addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

apply(Yb8 fin t Exit).
exact(Ydg8 bs pl rows n bo arr tx log buf extra en fin false row(Yv item)addr(n2w 1)rv
Le(Yb8 s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.

Theorem Yh5g(s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yau s ->Yau t.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(Yaaq s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(YGe s t Data Dom Byte Links).
- pose proof(Yb40 s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
apply(YGe mid t Final Df Bf).
apply(Yh5p u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:Yo u h)by(unfold Yo;now rewrite Gl).
refine(Yg2A s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Import QQL Q3b QqA QbR Qba Qb4.
Theorem Yd82 input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yau s ->Yau t.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(YoV input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(YuZ input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(Yh5g bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qcwp.

Module Qclw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Qcsg QsU QX5 QcM Qbk Qkb QaU Qrw Qba QqA Qah QbR Qaqn Qym.
Local Abbreviation body:=(Yrb).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Local Example keep_names:YapN YdNi names body=true.
Proof. vm_compute;reflexivity. Qed.


Import QaJZ QcC.
Theorem YcG6 input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n bs<=floor ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yau s ->Yau t.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(Yb1f input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(Yam _ _(proj1 Qrw.block_pointer_after_init)_ _ _ _ Cs
(proj2 Qrw.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked Yec st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(YbUI start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold YapN in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(Yao _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:Yo t h)by(unfold Yo;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yab5 s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))
Dom Byte(fun a L _=>High a L)). }

exact(Y3V s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Grp h h H Ht
(N.le_refl _)Dom Byte(fun _ x _ L _=>High x L)).
Qed.
End Qclw.

Module Qcck.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import QaIm QaF8 Qawo QcKM Qm8 Qf8 QqA Qb4.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YM1 allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.


Import Qcwp Qclw Qadd QgD QcC.
Theorem YeFz input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yau u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L & C & W);split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(Yb8 u v Fr W)]. }
assert(Calls:YlA checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeP _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L & Scan & W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(YcV _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz & Cz & _);refine(conj Lz(conj Cz _)).

exact(Yd82 input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec W).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);refine(conj Lz(conj Cz _)).

exact(YcG6 input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec W).
- rewrite Cu in Look;pose proof(YbP 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);refine(conj Lz(conj Cz _)).

exact(YGe en z Data Dom Byte W). }
apply(Frame(Yl t)t eq_refl).
refine(Y0R _ s pair(proj1 Ms)YM1 allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply YafX;exact(Yaoq checked_account_tail s pair p Sp).
Qed.
End Qcck.

Module QbKR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Local Abbreviation check := (Yh guestFn_check_transaction).
Import Q9p QamM Qb4m Qarf QSd QaeQ.
Import Qalc Qb4n Qb4o QdZ Qih.
Import QcKN QcKO Qawo QaV0.

Import Qadd Qcck QgD QcC.
Theorem Ykfl input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP p ->
caller_path YeW Yeo e YfP p ->lower<=clock e ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y6B p tx h ->
Ycs bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yau p ->exists bound,child_run YfP p Yr5 bound /\caller_path YeW Yeo e Yr5 bound /\

Yau bound.
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YQm YeW Yeo e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")Yay9 Yr5 eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9p.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9p.YboW p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(Yhyr input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P(Yn _ _ _ _ _ _ Out Here)Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Yb8 p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live).
pose proof Empty as(_ & Htx & _).
destruct(YeFz input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

exact(Yb8 last bound Final Sz).
Qed.
End QbKR.

Module QdGb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p QsQ.
Local Abbreviation mark:=(Yfy "acct").
Definition second_account_site:=match first_before mark YeW Yr5 with Some q=>q|None=>Skip end.
Import QabJ QaV1 QSd QcD.
Import QbHh Qalc QbPt QdZ.
Import QbTN QaF8 Qawo.

Import QbAl Qadd QgD QcC.
End QdGb.

Module Qbj5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QaV0 Qa9R QbnO Qawo.
Import QbnP QaAj QamM.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Import Qn0.
Import Qann QLu.
Import QakZ Qame.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import Qawd QbKR QcC.

Import QdGb QJp Qct.

Import Q9p.
Lemma Yc2v {F}(p x y:state 64 F):
code p=Yi ->child_run YfP p Yr5 x ->
child_run YfP p Yr5 y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,QJ.entry_call p(strlit "check_transaction")Yay9 Yr5 ls rt ->False).
{ intros ls rt(vs & Args & Look & _).
pose proof(Yai p _ _ _ _ _ _ _ _ M ProofBatch0076.Q9p.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold YfP in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
destruct(Yfy4 _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End Qbj5.

Module QbDQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p QsQ.
Local Abbreviation mark:=(Yfy "acct").
Definition second_account_site:=match first_before mark YeW Yr5 with Some q=>q|None=>Skip end.
Import QabJ QaV1 QSd QcD.
Import QbHh Qalc QbPt QdZ.
Import QbTN QaF8 Qawo.

Import QbAl Qadd QgD QcC.
Theorem Yg2X input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out Yr5 p ->
caller_path YeW Yeo e Yr5 p ->lower<=clock e ->
w2n YF<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->
Ycs bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yau p ->
exists bound,reached Yr5 p YoI bound /\
caller_path YeW Yeo e YoI bound /\
Ya bound(strlit "sender")key /\Ycs bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\Yau bound /\
(forall storage,w2n tx+72<=w2n storage ->Yhf tx storage p ->Yhf tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.QabJ.shape_checks as(First & Pure & Slots & Shape).
destruct(Yzh mark YeW _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y4V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YQm YeW Yeo e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]YoI eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s))in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
destruct(YDr input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YGe p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YaS7 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce(Yb8 s en eq_refl Live)Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Yb8 z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
intros storage Above Empty.
assert(Ee:Yhf tx storage en).
{ change(Yhf tx storage s);unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QbDQ.

Module QbnV.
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
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import Qav4 Q8d Qa8q QsQ Qbo.
Import QaV1 QbeU.
Import QbrX QbnN QaeQ QaD QqA QcD.
Import QbgH QabJ QVK Qxi QdP Qcw QSd QaaN QaQw.
Local Abbreviation cut := (before_mark YeW YoI).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YM1 allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(Yp2 balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:
code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->
QJ.entry_call caller(edit_name balance)args body ls rt ->
body=Yp2 balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S(vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.


Import Qadd QgD Qclw QcC.
Local Abbreviation watch:=(Yau(F:=HostMemory.HostMemory)).
Theorem Yhx5 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

(forall balance u v r,reached YfP price(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YH<=w2n bo ->
(forall b len a,regions b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory v a=memory u a) ->watch u ->watch v) ->

inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wedit Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(Yz9 _ _ _ _ _ Path)as(last & Before & Last).
destruct(YA3 _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(YUW start price lower bo M(Yad _ _ _ D)U P Rp
ltac:(pose proof(YaH _ _ _ _ Site);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu & Cu & Eu) & Wu);split;[|exact(Yb8 u v Fr Wu)]. split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yhf tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlA cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeP cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y4Z YeW YoI s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(YcV _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yfo _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> & Name).
pose proof(YaN _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(YcG6 input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec Wu)]. exact(conj Lz(conj Cz(YaeA bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(YbP 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(YGe en z Data Dom Byte Wu)]. split;[exact Lz|split;[exact Cz|]];unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y0R _ s pair(proj1 Ms)YM1 allowed Calls _ _(proj1 edits_checked)s last _
(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply YafX;exact(Yaoq cut s pair p Sp).
Qed.
End QbnV.

Module Qclx.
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
Import QbX QsU QY Qah QNj QLt QX5 QZ QaD QrK Qj8 Qcsg QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Lemma YgGo {F}(en z:state 64 F)result:
code en=Yi ->evaluate(Yrb,en)=(result,z) ->
FLOOKUP(globals z)journal_key=FLOOKUP(globals en)journal_key /\
FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr").
Proof.
assert(Ok:YapN YdNi[journal_key;strlit "heap_ptr"]Yrb=true)
by(vm_compute;reflexivity).
intros C Run;unfold YapN in Ok;cbn[List.forallb]in Ok.
apply Bool.andb_true_iff in Ok as(A & Rest);apply Bool.andb_true_iff in Rest as(B & _).
apply Bool.andb_true_iff in A as(Cl & Sf);apply Bool.andb_true_iff in B as(Cb & Sb).
split;[exact(Yao _ _ Cl(Yrb,en)C Sf _ _ Run)
|exact(Yao _ _ Cb(Yrb,en)C Sb _ _ Run)].
Qed.
Local Opaque evaluate guestAst Yi.

Lemma Ybbe {F}(e site:state 64 F)bs pl rows count bo arr tx log builder:
YaV e bs pl rows count bo arr tx log builder ->
Yau e ->w2n bs<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->memory site a=memory e a) ->
YyP e tx log ->YyP site tx log.
Proof.
intros(hp & _ & _ & Ptr & _ & _ & _ & Bound & Bs & Ts & _)Links Low Below Key Hp D B Mem
(Old & n & Count & Room & Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Last:Yo site hp)by(unfold Yo;rewrite Hp;exact Ptr).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a)by auto.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YaCN e site tx log hp n hp n Ptr Count(N.le_refl _)Old Last(N.le_refl _)Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & _ & H).
pose proof(Ytj e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yv r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YA in In;apply Keep;lia.
+ intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qclx.

Module QIR.
Import QaU Qcs QT.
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
Import Qclw QbnV QgD Qadd Qbe Qiw QVK QsU QbR QdP Qkg Qem QY QU QcD Qau QEz Qan Qbu Qaj Q9l QaN QaD QeP QaM QQ QD2 QaaN Q5Q QbgH QabJ QSd QDw Qab Qai QJ QaW Qac Qclx QK9 Qxi Qaa QN Qaq QaQw QaeQ Qa3 QG Qaz Qam QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Local Abbreviation cut := (before_mark YeW YoI).
Local Abbreviation edit_name:=QbnV.edit_name.
Local Abbreviation allowed:=QbnV.allowed.
Local Abbreviation edits_checked:=QbnV.edits_checked.
Local Abbreviation edits_bound:=QbnV.edits_bound.

Definition Yep {F} tx log(s:state 64 F):=Yau s /\YyP s tx log.

Theorem Yd80 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
(forall u v rv,reached YfP price Yrb u ->
Ycs bs pl rows n bo arr tx log buf regions u ->
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(Yrb,u)=(Some(panSem.Return rv),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->
forall b len a,regions b len ->YA b len a ->memory v a=memory u a) ->

w2n bs<=w2n log ->w2n log+YH<=w2n tx ->
(forall balance u v r,reached YfP price(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YH<=w2n bo ->
(forall b len a,regions b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory v a=memory u a) ->Yep tx log u ->Yep tx log v) ->

inv s ->Yep tx log s ->inv e /\Yep tx log e /\
(forall b len a,regions b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory e a=memory s a).
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Workspace Blob LowJ EndJ0 Wedit Init StartW.
set(kept:=fun u:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory u a=memory s a).
set(pair:=fun u=>inv u /\Yep tx log u /\kept u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(Yz9 _ _ _ _ _ Path)as(last & Before & Last).
destruct(YA3 _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(YUW start price lower bo M(Yad _ _ _ D)U P Rp
ltac:(pose proof(YaH _ _ _ _ Site);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu & Cu & Eu) & Wu & Prior);split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal memory Fr:memory v=memory u);exact(Prior b len a Reg InA Gap)];split;[exact(Yb8 u v Fr(proj1 Wu))|
refine(Ybbe u v bs pl rows n bo arr tx log _(proj1 Lu) (proj1 Wu)LowJ EndJ0 _ _ _ _ _(proj2 Wu));
try intros;rewrite ?(f_equal globals Fr:globals v=globals u),?(f_equal memory Fr:memory v=memory u);
try reflexivity;[exact(f_equal memaddrs Fr)|exact(f_equal be Fr)]]]. split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yhf tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlA cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeP cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y4Z YeW YoI s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L & Scan & Empty) & Wu & Prior).
apply(Frame z(Yl z)eq_refl).
pose proof(YcV _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yfo _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> & Name).
pose proof(YaN _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))Workspace SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|split;[|intros b len a Reg InA Gap;exact(eq_trans(Words b len a Reg InA Gap)(Prior b len a Reg InA Gap))];exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(YgGo en z _(proj1 Me)Exec)as(Key & Hp).
split;[|split;[|intros b len a Reg InA Gap;exact(eq_trans(Blob en z val Inner L Scan Exec High b len a Reg InA)(Prior b len a Reg InA Gap))];split;[exact(YcG6 input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec(proj1 Wu))|
exact(Ybbe en z bs pl rows n bo arr tx log _(proj1 L) (proj1 Wu)LowJ EndJ0 Key Hp Dom Byte High(proj2 Wu))]]. exact(conj Lz(conj Cz(YaeA bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(YbP 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
pose proof(f_equal snd Data:globals z=globals en)as Gl.
split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal fst Data:memory z=memory en);exact(Prior b len a Reg InA Gap)];split;[exact(YGe en z Data Dom Byte(proj1 Wu))|
exact(Ybbe en z bs pl rows n bo arr tx log _(proj1 L) (proj1 Wu)LowJ EndJ0
ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)Dom Byte
ltac:(intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity) (proj2 Wu))]]. split;[exact Lz|split;[exact Cz|]];unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y0R _ s pair(proj1 Ms)YM1 allowed Calls _ _(proj1 edits_checked)s last _
(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init(conj StartW(fun _ _ _ _ _ _=>eq_refl))))).
intros p Sp;apply YafX;exact(Yaoq cut s pair p Sp).
Qed.

Theorem Yhx4 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\Yhf tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

w2n bs<=w2n log ->w2n log+YH<=w2n tx ->
(forall balance u v r,reached YfP price(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YH<=w2n bo ->
(forall b len a,regions b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory v a=memory u a) ->Yep tx log u ->Yep tx log v) ->

inv s ->Yep tx log s ->inv e /\Yep tx log e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR LowJ EndJ0 Wedit Init StartW.
destruct(Yd80 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros en nib At Nib NB b len O;specialize(FloorR b len O);lia)
ltac:(intros u v rv At Layout Scan Run High b len a O CellA;apply High;specialize(FloorR b len O);unfold YA in CellA;lia)
LowJ EndJ0 Wedit Init StartW)as(Result & Links & _).
exact(conj Result Links).
Qed.
End QIR.

Module QbZb.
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
Import Qci Qah Qax QX5 Qb9p Qbu QaD Qj8 QCH Qbz Qdc QabJ Qn0 Qc1 QJ QK9 QEF QN Qx2 QaO Qad QAc QaT Qfs QcC.
Open Scope N_scope.

Local Definition Ydjo(p:prog 64):=match p with
| Seq Skip(Dec k _ _ _) => bool_decide(k=strlit "blob_gas_fee")
| _=>false end.
Local Definition YeSf:=before_mark Ydjo(YdF false).
Local Definition YiJa:=Eval vm_compute in fwd_iter 28(Qdc.callees YeSf).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))YiJa.
Lemma YiJc:
List.forallb(Qah.entry_ok journal_key fee_member)(functions guestAst)=true /\
keeps_key journal_key fee_member YeSf=true /\
List.forallb(YaE Ydjo Yxc)(functions guestAst)=true /\
checked_spine Ydjo Yxc(YdF false)=true /\
Ydjo YoI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Theorem Yhyx {F}(pre mid q:state 64 F):
code pre=Yi ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
reached(YdF false)mid YoI q ->
FLOOKUP(globals q)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run To.
pose proof(Ye5 _ _ _ _ C(seq_right_run _ Skip _ _ Run))as Cm.
destruct YiJc as(Closed & Rule & Ex & Check & Mark).
pose proof(YSE _ _ Ex _ Check _ _ _ Cm To Mark)as Way.
destruct(YfW _ _ _ _ _ Way)as(t & Ev & E).
rewrite <-(f_equal snd E:globals t=globals q).
exact(eq_trans(Yao _ _ Closed(YeSf,mid)Cm Rule _ t Ev)
(YcRp pre mid C Run)).
Qed.

Lemma Ydg7 {F}(pre mid q:state 64 F)bs tx log:
code pre=Yi ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
reached(YdF false)mid YoI q ->
FLOOKUP(globals q)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals q)(strlit "ts")=Some(ValWord tx) ->
w2n log+YH<=w2n tx ->Yau q ->YyP q tx log.
Proof.
intros C Run To Bs Ts End Links.
pose proof(Yhyx pre mid q C Run To)as Zero.
destruct(Links bs tx Bs Ts)as(Floor & Linked & _).
split.
- intros hp count Ptr Name off I;rewrite Zero in Name;injection Name as <-.
assert(Spec:exists r,List.In r tx_rows /\record_offset r=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)
|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];
split;try reflexivity;cbn[tx_rows List.In];tauto. }
destruct Spec as(spec & Member & <-).
destruct(Linked spec Member)as(h & r & H & Slot & Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Floor spec _ Member Slot)as Low.
exists r;exact(conj Slot(conj Ready(conj(YHK q hp log r Ready ltac:(lia))
(YgVh q log hp r)))).
- exists(n2w 0);exact(conj Zero(conj(N.le_0_l _)(Ygeq q log _))).
Qed.
End QbZb.

Module QbPI.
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
Import Qbj5 Qawd QbDQ QgF QbR QeH Qkg Qem QT Qah QU Qau QEz Qan Qame QaU Qaj QaN Qba QaD Qbk QaM QQ Qcs QD2 Q9G QakZ Q3b QQL Qae8 QaV0 QSd QqA QDw Qai Qa9R Qn0 Qaf Qc1 QJ QIR QbZb Qaa QN Qaq QaQw QaeQ QG Qaz Qam QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Definition YcA1(start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price(Yp2 balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage s ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

w2n bs+80<=w2n log ->w2n log+YH<=w2n bo ->
Yep tx log s ->Yep tx log t.

Theorem Yhyt input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo e YfP p ->

child_run YfP p Yr5 bound ->
Yau bound ->

YcA1 start lower ->forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->Yep tx log e.
Proof.
intros D start U P(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap)Head Tail Edge0 Links Edits.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YbTs input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(Ycwh input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(Yc2v p bound0 bound(YN _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(Yg2X input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)FromPre));exact Journal. }
destruct(YUW start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch & actual & ScratchEnd & LogEnd & Names).
destruct(Names _ _(reached_root YfP p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_ & _ & _ & _ & _ & _ & _ & _ & Bq & Tq & _) & _).
pose proof(YuZ input ctxt s0 k out _ q bs scratch D Ro
(Yn _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(Ydg7 pre m q bs tx log PreCode Fresh
(Yn _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
assert(StepEdit:forall balance u v r,reached YfP p(Yp2 balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
(Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\Yhf tx storage u) ->
evaluate(Yp2 balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YH<=w2n bo ->
(forall b len a,regions b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory v a=memory u a) ->
Yep tx log u ->Yep tx log v).
{ intros balance u v r R Jv ArgName(LayEd & ScanEd & EmEd)BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len[[_ Hi]|[-> ->]];lia)
ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd ltac:(lia)LogEnd).
}
destruct(Yhx4 input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(intros b0 len[[_ Hi]|[-> ->]];lia)ltac:(lia)ltac:(lia)StepEdit(conj Lq(conj Cq Eq)) (conj Mq Old))
as((((_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _) & _) & FinalLinks).
intros tx0 log0 T0 J1.
rewrite Te in T0;injection T0 as <-.
rewrite(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))in J1;injection J1 as <-.
exact FinalLinks.
Qed.
End QbPI.

Module Qcly.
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
Import QVK Qci QbR Qem QY Qah QU QEz QX5 Qan Qbu Qaj Q4t QaD Qdj QaM QQ Qcs Qdc QD2 Q3b QQL QabJ QSd QQA QDw Qai QlC Qaf QJ Qcn QRP QIR Qb4I QbPI Qaa QN Qaq Qih QG Qaz Qad Qam.
Open Scope N_scope.
Local Definition edit_cut:=before_mark YeW YoI.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qdc.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma YfSC:
List.forallb(Qah.entry_ok(strlit "ws")edit_member)(functions guestAst)=true /\
keeps_key(strlit "ws")edit_member edit_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Lemma Yds9 {F}(e site:state 64 F):
code e=Yi ->caller_path YeW Yeo site YoI e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(YfW _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(Yao _ _(proj1 YfSC)(edit_cut,e)C(proj2 YfSC)_ t Run).
Qed.

Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let base:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price YoI s ->caller_path YeW Yeo e YoI s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned base key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YcA1 start lower ->
Ycs bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
Yhf tx storage s ->Yep tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Yba start world) ->
admission_cache s bs pl rows n bo arr tx log buf ->
admission_cache e bs pl rows n bo arr tx log buf /\Yep tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work(world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & nib & K & Nib).
assert(Digits:Yho start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=YaL8 bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len[[[_ High]|[-> ->]]|[(-> & _)|(Seg & _)]];try lia.
pose proof(Ytb _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price Site)))as Cs.
destruct(Yd80 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(YkW input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(YcA start))YaD=Some(ValWord w))in W;rewrite K in W;
injection W as <-;specialize(Cover b len O);lia)
ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(Yb1e input ctxt s0 k u v world rv D Digits
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold YA in InX;lia)
ltac:(lia)EndJ
ltac:(intros balance u v r R JU Arg((Active & Ext & Apart) & Su & Ru)Run Time LogEnd Words;
refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len[[_ Hi]|[-> ->]];lia|
split;[exact Active|split;[intros h H b len O;exact(Ext h H b len(or_introl O))|
intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(YceX s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root))Links)
as((Le & _) & Result & Keep).
split;[|exact Result].
destruct(Yz9 _ _ _ _ _ Path)as(last & Run & Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Low ltac:(lia)Cache Place Gap
(Yds9 s e Cs Path)_ _ Le Keep).
- rewrite <-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite <-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Qcly.

Module QcLG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QbAl QgD Qadd QbL QbR QjN Qem QT QU QbTN Qan Qbg Qaj QMX QaM QQ QD2 Q5Q Q3b QQL QaV0 QDw Qab Qai QJ QaW Qac QbuK Qe4 Qaa QN Qawo QG Qaz Qam Qbl Qtm QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Local Abbreviation mark:=(Yfy "sender").
Import extra.
Local Abbreviation check := (Yh guestFn_check_transaction).
Local Abbreviation acct := (Yh guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y6B s tx h ->
query_owned regions key ->Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
Yau s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
Ya next(strlit "sender")key /\YB2 next tx key /\
Ycs bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\Yau next /\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.Qadd.Yae1 as(Prefix & Pure).
destruct(YgP _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(Yjy _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(Y4V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YbyR input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite ProofBatch0124.Qadd.YaSU in Sub,Seen.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YaN _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Y6B en tx h).
{ apply(Ycax s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(YcQy input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yau en).
{ apply(Yb8 seen en eq_refl).
exact(YGe s seen Data(YbN _ _ _ _ Seen)
(Qbg.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YaS7 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(Yb8 mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data
(YbN _ _ _ _ Seen)(Qbg.reached_byte_order _ _ _ _ Seen)Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out(Yn _ _ _ _ _ _ Site Enter)Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Get ltac:(cbn in Time;lia)Lc). }
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcLG.

Module QcLH.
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
Import Qf8 QsU QbR Qem Qm8 QT Qah QX5 Q4t QQ Qdc QD2 Q9O Qabz Q3b QQL QqA QlC Qaf QJ Qb4I QbuK Qaa QN Qaq Qih QG Qaz Qad.
Open Scope N_scope.
Local Definition suffix_cut:=Q9O.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qdc.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Lemma Yd0E:
List.forallb(Qah.entry_ok(strlit "ws")suffix_member)(functions guestAst)=true /\
keeps_key(strlit "ws")suffix_member suffix_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.

Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let base:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out suffix_cut s ->
w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & _).
assert(Digits:Yho start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=YaL8 bs world item base).
set(saved:=YaL8 bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->YA b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len[Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a(Sub b len R)W);[exact(Prev b len a R W)|].
destruct(YoV input ctxt s0 k out _ u D Out Here)as(block & Name & Key).
destruct L as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(YuZ input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_ & Later)]];[contradiction| |];unfold YA in W;lia. }
assert(Price:forall u v r,reached suffix_cut s Yrb u ->
evaluate(Yrb,u)=(Some(panSem.Return r),v) ->Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(Yb1e input ctxt s0 k u v world r D Digits
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_ & _ & _ & Room & Ready).
destruct R as[Bad|[(-> & _)|(Seg & _)]];[contradiction|unfold YA in W;lia|].
pose proof(Ytb _ _ _ Ready _ _ Seg);unfold YA in W;lia. }
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply Qf8.active_key_region|exact H])
ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W))Code Price Run
(conj(YceX s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active & Ext & Apart) & _ & Keep).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Out Site))as Cs.
pose proof(Yao _ _(proj1 Yd0E)(suffix_cut,s)Cs(proj2 Yd0E)_ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item(fun _ _=>False)Low Log Cache Place Gap Gl Dom Byte _
(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End QcLH.

Module Qclz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QgD Qcck QbR Qkg Qem QT QU QEz Qan QaN QaM QD2 Q9p Q3b QQL QaV0 QDw Qai Qaf QJ Qac QcLG QbuK QcLH Qaa QN QG QOe Qaz Qam QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Local Abbreviation mark:=(Yfy "sender").
Import extra.
Local Abbreviation check := (Yh guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out YfP p ->
caller_path YeW Yeo e YfP p ->lower<=clock e ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y6B p tx h ->
Ycs bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yau p ->exists bound,child_run YfP p Yr5 bound /\caller_path YeW Yeo e Yr5 bound /\

Yau bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YQm YeW Yeo e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")Yay9 Yr5 eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9p.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9p.YboW p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Yb8 p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live & FirstCache).
pose proof Empty as(_ & Htx & _).
destruct(YeFz input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

split;[exact(Yb8 last bound Final Sz)|].
intros Log Cache.
change(located_cache start(Yl z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Log Low Buf Code Tx Lm Cm End(FirstCache Log Cache)).
Qed.
End Qclz.

Module QclA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QbAl QgD Qadd QbL QbR Qkg QSN Qem QY QT QU QcD QEz Qan Qbg Qaj QaN QaM QQ QD2 QaV1 Q5Q Q3b QQL QabJ QSd QsQ QDw Qab Qai QJ QbuK Qaa QN QG QOe Qaz Qam Qtm QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Local Abbreviation mark:=(Yfy "acct").
Definition second_account_site:=match first_before mark YeW Yr5 with Some q=>q|None=>Skip end.
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out Yr5 p ->
caller_path YeW Yeo e Yr5 p ->lower<=clock e ->
w2n YF<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->
Ycs bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yau p ->
exists bound,reached Yr5 p YoI bound /\
caller_path YeW Yeo e YoI bound /\
Ya bound(strlit "sender")key /\Ycs bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\Yau bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->Yhf tx storage p ->Yhf tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.QabJ.shape_checks as(First & Pure & Slots & Shape).
destruct(Yzh mark YeW _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y4V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YQm YeW Yeo e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]YoI eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s))in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
destruct(YDr input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YGe p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YaS7 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce(Yb8 s en eq_refl Live)Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Yb8 z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia)Log Low Buf ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Run ltac:(lia)Lc).
- intros storage Above Empty.
assert(Ee:Yhf tx storage en).
{ change(Yhf tx storage s);unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QclA.

Module Qc6N.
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
Import QbX Qbj5 Qawd QgF QbR QeH Qas Qkg Qah QU Qau QEz Qame QaU Qaj QaN Qba Qbk QaM QQ Q9G QakZ Q3b QQL Qae8 QaV0 QqA Qai Qa9R Qn0 Qaf Qc1 QJ QRP QIR QbZb Qcly QbPI QbuK Qclz QclA Qaa QN QaeQ QG Qam QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo e YfP p ->

Yau p ->YcA1 start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf) ->
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf /\Yep tx log e.
Proof.
intros D start U P(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap)Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YbTs input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(Ycwh input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)
as(bound & Edge0 & _ & Links & PriceCache).
assert(E:bound0=bound)by exact(Yc2v p bound0 bound(YN _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupCache & LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)FromPre));exact Journal. }
destruct(YUW start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch & actual & ScratchEnd & LogEnd & Names).
destruct(Names _ _(reached_root YfP p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_ & _ & _ & _ & _ & _ & _ & _ & Bq & Tq & _) & _).
pose proof(YuZ input ctxt s0 k out _ q bs scratch D Ro
(Yn _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(Ydg7 pre m q bs tx log PreCode Fresh
(Yn _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.

destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work & Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(lia)ltac:(lia)Edits Lq Cq Eq(conj Mq Old)Work Cache)
as(Result & Live).
exists tx,log,buf;split.
- destruct Result as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _);exact Te.
- refine(conj(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))(conj(conj _ Result)Live)).
intros w W;apply Work;rewrite <- (Yds9 q e(YN _ _(YN _ _(proj1 M)_ _ Rp)_ _ Second)Final);exact W.
Qed.
End Qc6N.

Module QcLI.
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
Import QgJ Q4A.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qbb.
Import QKh.
Import Qii Qmy Qa9.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.

Import QbX Qb5 Qbn Qcb Qeu Qng QQ0 Qan Qg6 Qb7.

Import QcC QPk QgA.
Import Qf8 Qaz.
Import Qck QaD.
Lemma Yhyf bs pl rows n bo arr tx log builder:
Yda(Ybp bs pl rows n log bo arr builder tx)tx log YH.
Proof. left;right;right;right;left;right;auto. Qed.
Lemma Ygd7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YH<=w2n a) ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds)Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(YaO s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
pose proof(Apart _ _ _ _(Yhyf bs pl rows n bo arr tx log builder)Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YS in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma YeCJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(exists hp stop,Yo s hp /\Yo t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n log \/w2n log+YH<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group BoLo ArrLo(hp & stop & H & P & Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(Ygd7 s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ygd7 s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcLI.

Module QdGc.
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

Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ Qaf QU Qcp Qaz QaO Qab.

Import QcLI Qcsj QgD QcC.
Theorem Yhyg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->

Yau s ->Yau t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit & Cover)Run Links.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(YWF(Yh guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:Yo en next)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }

apply(Yb8 fin t Frame).
refine(Ydg8 bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E)Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body).
refine(YeCJ s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span)))))Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
End QdGc.

Module QcLJ.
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

Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ QU Qcp Qaz QaO Qab.
Import QbPr QbPs Qx8 Qbs QaB QdV QaT Qaf Qav.
Import extra.

Import QdGc QcC QgD.
Theorem Yd89 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(YC3 TransactionWrite expr out,s)=(None,t) ->

Yau s ->Yau t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run Links.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=Yv item)in *.
assert(Dst:eval s(YC5 TransactionWrite)=Some(ValWord tab))
by(exact(YAZ s "ts" tx 16 tab Ts Slot)).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(Yb8 z(set_locals(locals s)z)eq_refl).
exact(Yhyg en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body
(Yb8 s en eq_refl Links)).
Qed.
End QcLJ.

Module Qcwq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbT Qbb Qas Qem QY QT QU QLt QZ Qb5 QaNT QaD QrK Qj8 QbGj QQ Qa9 QD2 QcIB Qbn ProtectedGlobal QbW QK9 QaG QN Qaq Qar QaO Qad Qbm QaT Qcd QchS Qcb QcC QfS.
Import Qjc Qa4 QFW QEF QeE.
Open Scope N_scope.
Lemma Ygfv {F}(s:state 64 F)hp row key next arrays:
w2n hp<=w2n(array_keys arrays) ->YV5 hp row key ->YaM s next(Ydt row arrays) ->w2n hp<=w2n next ->
YV5 next(Ydt row arrays)key.
Proof.
intros Start(stop & Ak & Az & End & Top & Apart)((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
exists stop;refine(conj Ak(conj Az(conj End(conj(N.le_trans _ _ _ Top Grow)_)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact(N.le_trans _ _ _ Top Start).
- left;cbn[Ydt Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[Ydt Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma Yd86(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->Yau s ->
(in_block=true ->row=YaC) ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YyP s tx log ->YyP t tx log.
Proof.
intros Layout;pose proof(proj1 Layout)as Active;destruct Layout as((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart).
intros Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YcS s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(YaO s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Yct key(record_key_size row)a ->exists b len,combined b len /\YA b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:YaM s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya6 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yb2I s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros(Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yh guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@Yvk F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off FitO;unfold Yj;apply(proj2 Tframe);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Log:combined log YH)by(left;left;right;right;right;left;right;auto).
destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt FitO.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply(W _ _ _ Log);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yo in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
Yj t(YgA log i)o=Yj s(YgA log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yv item=Yv r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Ya6 s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(Ydt item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(Ydt item a)ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(YJ7 s t log(w2n num)(w2n num)hp stop item(Ydt item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(Y5L hp item ky stop Region(proj1 Span)).
-- exact(Ygfv t hp item ky stop a Fresh Region New(proj1 Span)).
+ assert(Ne:Yv item<>Yv r)by(intro E;assert(Bb:bool_decide(Yv item=Yv r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YJ7 s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame(fun k R=>Y5L hp r k stop R(proj1 Span))Saved))].
apply(YpT t hp stop r(proj1 Span));apply(Yed s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(Ybg s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yj s tx(record_offset spec)=Word(Yv q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)
(YaO s hp q(proj1(proj1 Group q InQ))));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End OrdinaryMarks.
End Qcwq.

Module QauU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdV QgD Qcp Qbb Qas Qem QY QT QU QlY Qb5 Qj8 QCH QaI QQ QD2 QDw QaFf Qbn QJ Qac QIR QK9 Qcwq QEF QN Qaq Qar Qaz QaO Qad Qbm QaT Qcd QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YA1 {F}(s t:state 64 F)tx log:
Yl t=Yl s ->YyP s tx log ->YyP t tx log.
Proof.
intros Frame(Old & n & Count & Room & Target).
split.
- intros h c H C off I.
change(Yo(Yl t)h)in H.
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord c))in C.
rewrite Frame in H,C.
destruct(Old h c H C off I)as(r & Sl & Ready & Apart & Keys).
exists r;split;[change(Yj(Yl t)tx off=Word(Yv r));rewrite Frame;exact Sl|].
refine(conj(YhL s t h r Frame Ready)(conj Apart _)).
change(Ykv(Yl t)log(w2n c)h r);rewrite Frame;exact Keys.
- exists n;split;[rewrite(f_equal globals Frame:globals t=globals s);exact Count|].
split;[exact Room|].
change(YrX(Yl t)log(w2n n)(fun tab _=>exists off,List.In off[16;48;64] /\Yaj(Yl t)tx off tab)).
rewrite Frame;exact Target.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (Ycs bs pl rows count bo arr tx log buf extra).
Lemma Yjlf(s t:state 64 F)addr ret :
mapped s ->Lyt s ->Yau s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YyP s tx log ->YyP t tx log.
Proof.
intros M Layout Links Addr[Fit Query]Run Old.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).

assert(Le:Yau ent)by exact(Yb8 s ent En Links).
apply(YA1 fin t tx log Exit).
exact(Yd86 bs pl rows count bo arr tx log buf extra ent fin true YaC(Yv item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body(YA1 s ent tx log En Old)).
Qed.
Lemma Yjlu(s t:state 64 F)addr :
mapped s ->Lyt s ->Yau s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
YyP s tx log ->YyP t tx log.
Proof.
intros M Layout Links Addr[Fit Query]Run Old.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).

assert(Le:Yau ent)by exact(Yb8 s ent En Links).
apply(YA1 fin t tx log Exit).
exact(Yd86 bs pl rows count bo arr tx log buf extra ent fin false row(Yv item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body(YA1 s ent tx log En Old)).
Qed.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->YA b len a ->memory t a=memory s a).

Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem Yjk7(s t:state 64 F)addr rv :
mapped s ->Lyt s ->scan s ->Yep tx log s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->Yep tx log u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v /\scan v /\Yep tx log v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t /\scan t /\Yep tx log t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Lyt u /\scan u /\Yep tx log u)
_ _ _ s t addr rv M(conj L(conj C Links))Q Addr _ Run).
- intros u v Frame(Lu & Cu & W);split.
+ change(Lyt(Yl v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Yb8 u v Frame(proj1 W))(YA1 u v tx log Frame(proj2 W))).
- intros u v key Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(Yd87 bs pl rows count bo arr tx log buf extra u v key Mu Lu(proj1 W)K Covered Mark)(Yjlu u v key Mu Lu(proj1 W)K Covered Mark(proj2 W))))).
- intros u v key r Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(Yd85 bs pl rows count bo arr tx log buf extra u v key r Mu Lu(proj1 W)K Covered Mark)(Yjlf u v key r Mu Lu(proj1 W)K Covered Mark(proj2 W))))).
- intros u v r Here(Lu & Cu & W)Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End QauU.

Module QclB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QgD Qadd QcLJ QaB Qem QY QT Q8d QU QT9 QcD QaD QQ QD2 Q5Q QbYT QDw Qac Qag QIR Qclx QK9 QauU Qgh Qayi Qaz QaO Qbm QaT QbOy QQf Qx8 QcE.
Open Scope N_scope.
Import Parameters.

Import Ast.
Import extra.
Definition Yd88 {F}:=
forall(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value,
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(YC3 TransactionWrite expr out,s)=(None,t) ->

Yep tx log s ->YyP t tx log.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Hypothesis Writer:Yd88(F:=F).
Local Abbreviation layout := (Ycs bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition Yaat(s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj s tx 32=Word storage /\ Yd5 s storage.
Theorem Yi6p(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->Yaat s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
Yep tx log s ->Yaat t /\Yep tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=Yep(F:=F)tx log).
set(P:=fun u:state 64 F=>exists v,mapped v /\Yx u=Yx v /\memaddrs u=memaddrs v /\be u=be v /\Yaat v /\kept v).
assert(Get:forall u,P u ->Yaat u /\kept u).
{ intros u(v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold Yaat,Yd5,Yj in *;rewrite Mem,Gl;auto 9|].
split;[exact(YGe v u Data Dom Byte(proj1 W))|].
exact(Ybbe v u bs pl rows n bo arr tx log _(proj1 Lv) (proj1 W)ltac:(lia)ltac:(lia)
ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)Dom Byte ltac:(intros;rewrite Mem;reflexivity) (proj2 W)). }
assert(Build:forall u,mapped u ->Yaat u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:YaNo P).
{ intros u v Mem Gl Dom Be(x & Mx & D & B & E & Invx & W);exists x;unfold Yx in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(YciX P key Data _ _ s t val ret M(Build s M Inv Links)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(YP _ _ _ _ Write Mu)|unfold Yaat,Yd5;rewrite Root;auto 8|].
split;[exact(Yd89 u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write(proj1 W))|].
exact(Writer u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:Y02 u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YQn u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma Ydzl(u v:state 64 F):
Yl v=Yl u ->Yaat u ->Yaat v.
Proof.
intros Frame(Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(Yl v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yl v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(Yl v))(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj(Yl v)tx 32=Word storage /\Yd5(Yl v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem Yi6q(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->Yaat s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Ywb,s)=(Some(panSem.Return ret),t) ->
Yep tx log s ->Yaat t /\Yep tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(YaB _ _ s t ret(eq_refl:falls_through(Yyz(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(Y9z s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val
(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Yi6p en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(Ydzl s en Entry Inv)A V Body(conj(Yb8 s en Entry(proj1 Links))(YA1 s en tx log Entry(proj2 Links))))as(I & W).
pose proof(eq_trans(Yjk _ _ _ _ End)Exit)as Last.
split;[exact(Ydzl fin t Last I)|].
exact(conj(Yb8 fin t Last(proj1 W))(YA1 fin t tx log Last(proj2 W))).
Qed.
End SenderCommit.
End QclB.

Module QclC.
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
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.

Lemma Ydg6 {F}(e site:state 64 F)bs pl rows count bo arr tx log builder hp top:
YaV e bs pl rows count bo arr tx log builder ->
Yau e ->w2n bs<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
YyP e tx log ->YyP site tx log.
Proof.
intros(h & _ & _ & Ptr & _ & _ & _ & Bound & Bs & Ts & _)Links Low Below Key H Last Grow D B Keep
(Old & n & Count & Room & Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as Eq;subst h.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YaCN e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & _ & Upper).
pose proof(Ytj e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yv r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YA in In;apply Keep;lia.
+ intros i off Lt Fit;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QclC.

Module QclD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QrB QbAl QgD QaJZ QbL QbR Qas Qem QT Q8d QU Qan Qbg Qaj QaD QQ Qcs QD2 QaV1 QHU QSd QsQ QDw Qab Qai QJ Qa8q Qac QIR Qclx QclC QK9 Qe4 Qaa QN QaQw QbeU QG Qaz Qad Qam QcC Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Definition Ye6e(start:state 64 HostMemory.HostMemory)lower:=
forall s t bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv,
reached QG.entry_call start(Yh guestFn_get_account)s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yau s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YyP s tx log ->YyP t tx log.

Theorem Yhyh input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out(Yp2 balance)s ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ye6e start lower ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yep tx log s ->exists mid fin,reached(Yp2 balance)s Ywb mid /\
evaluate(Ywb,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ycs bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
Yep tx log mid /\
Ya mid(strlit "addr")key /\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Getter LowJ HighJ(Links & J0).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Yp2 balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(YaS7 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Yb8 s en eq_refl Links)Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Je:YyP en tx log).
{ exact(Ybbe s en bs pl rows n bo arr tx log _(proj1 Layout)Links ltac:(lia)HighJ
eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)J0). }
pose proof(Getter en z bs pl rows n bo arr tx log buf cell dir floor regions nib key value
(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Yb8 s en eq_refl Links)Q Name Get ltac:(lia)
LowJ HighJ Je)as Jz.
assert(Amount:YbkM b balance).
{ intros Bal x X;apply(Yb7F start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(YcAY _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yaa h(n2w 56))in *.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(YYc b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ split;[|refine(Ydg6 z mid bs pl rows n bo arr tx log _ h top Group Kz ltac:(lia)HighJ
_ Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)Jz);
rewrite G,FLOOKUP_UPDATE;reflexivity].
refine(Y3V b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm h top Hp Ht
ltac:(lia)Dm Be _(Yb8 z b eq_refl Kz)).
intros hh x Hh _ Ex;change(Yo z hh)in Hh;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Old x Ex).
+ split.
* unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YaeA bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QclD.

Module QdGd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaJZ Qcp Qas Qem Qrc QdU QqY QT Qah QU Qan Qaj QaD Qj8 QQ Qcs QD2 QHU QDw Qab Qai Qaf QJ QIR QclC QauU Qaa QN QG Qaz QaO Qad Qnn QfN QfW QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yhyw input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
w2n bs<=w2n log ->w2n log+YH<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
(Yep tx log en ->Yep tx log last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)Run Cut LowJ EndJ.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjH en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YaMO input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(Yun en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(YaTM input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yazp input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

split.
- exact(YYc en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros(Links & OldJournal);split.
2:{ assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
exact(Ydg6 en last bs pl rows n bo arr tx log builder hp next G Links LowJ EndJ
(Yao _ _(proj1 Check)(after_block_read,en)C(proj2 Check)_ _ Run) (proj1 Dir)(proj1 Out)Grow Dom Byte Old OldJournal). }
refine(Y3V en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte _ Links).
intros h0 x Ph;unfold Yo in Ph;rewrite(proj1 Dir)in Ph;injection Ph as <-;exact(Old x).
Qed.
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Theorem Yhyj input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=w2n log ->w2n log+YH<=w2n tx ->Yep tx log s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
Yep tx log t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C LowJ EndJ Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(Yjk7 bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YbKV Here));exact Nib. }
destruct(Yhyw input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia)LowJ EndJ)as(Lv & Cv & W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QdGd.

Module QcLK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QrB QgD QaB Qem QT Qah QU Qau Qaj Qj8 QQ QD2 Qab QbN Qaf QJ Qac QclC QclD QauU QdGd Qe4 Qgh QN QoD QG QBX.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Local Abbreviation account := (Yh guestFn_get_account).

Theorem Yg4e input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
Ye6e(set_clock k s0)lower.
Proof.
intros D s t bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut LowJ EndJ Old.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yvf in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le & Ce).
destruct(Yhyj input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce ltac:(lia)EndJ(conj(Yb8 s en eq_refl Links) (YA1 s en tx log eq_refl Old))Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
pose proof(Yb8 z b eq_refl(proj1 Saved))as LbLinks.
pose proof(YA1 z b tx log eq_refl(proj2 Saved))as Jb.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
apply(YA1 mid t tx log Result).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Jb].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
assert(Check:List.forallb(Qah.entry_ok journal_key empty_account_family)(functions guestAst)=true /\
keeps_key journal_key empty_account_family YfY=true)by(vm_compute;split;reflexivity).
exact(Ydg6 b mid bs pl rows n bo arr tx log _ hp top Group LbLinks ltac:(lia)EndJ
(Yao _ _(proj1 Check)(YfY,b) (YN _ _(proj1 M)_ _ E) (proj2 Check)_ _ Call)
Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H)Jb).
Qed.
End QcLK.

Module QbAp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QgD Qau Qaj QaN QQ QqA Qab Qai QclB QbPI QcLK QclD QauU Qaa QN QaeQ QG.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Theorem YcA0 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yd88(F:=HostMemory.HostMemory) ->YcA1 start lower.
Proof.
intros D start U P Writer out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut LoJ EndJ Links.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhyh input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut(Yg4e input ctxt s0 k lower D)LoJ ltac:(lia)Links)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(YUW start price lower bo M(Yad _ _ _ D)U P Rp
ltac:(pose proof(YaH _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(YuZ input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia)Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(Yi6q bs pl rows n bo arr tx log buf cell dir floor regions key storage Writer mid fin copied rv Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit Words)
as(Ifin & W).

exact(conj(Yb8 fin t Exit(proj1 W))(YA1 fin t tx log Exit(proj2 W))).
Qed.
End QbAp.

Module Qc6O.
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
Import Qak QaI QcD QWF Qaf Qat Qag Qbe QfI QT QFe QY.
Import QG Qaa Qvy Qdf Qbv QaP Qav QaW.
Import QazD Qbs QcE QKy Qc0 Qam QaB QaZ.
Import Qq8 QaL QZ QaJ.
Import QG4.
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Import QZ.
Import QFW Qdk Qc9 QaI Qat.
Import Qbe QaB QT Q8d QU QaD QrK QQ QbD QJ Qac Qe4 QN Qad Qae.

Import QEF.
Import QG4 QbhS QbjC Qay2 QbhR QapY QyX Qag QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QaHU Qbzb Qb9m QbSu Qge Qth Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcXh.
Theorem YiYD {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->
reached root start(YaBt deleting tail)s ->evaluate(YaBt deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Ya5A=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n hp+w2n bytes<=w2n(Yaa hp bytes)<=w2n Yy /\Yo z(Yaa hp bytes) /\(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)(Yaa hp bytes)outer) /\YwP s z hp log /\globals z=globals s |+(strlit "heap_ptr",ValWord(Yaa hp bytes)).
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold YaBt in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgA log i)off=Yj s(YgA log i)off).
{ intros i off In Size;destruct(Yxp log i ltac:(lia)Bound)as(Pos & End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
destruct(YkkE root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _) & Keep & Away).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|exact(eq_trans Names G)]].
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold YanB;destruct(Yxp log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(Y5L hp outer key(Yaa hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeK6 s hp outer(Yaa hp bytes)Row Align).
+ unfold Yaa;apply aligned_align.
+ rewrite Id in T;rewrite <-(YbIN s hp outer bytes Row T Read);exact Span.
Qed.
Theorem Ygez {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
aligned 3 hp ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)top outer) /\YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top).
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(YiYD root start b last false YEL hp log n tab(Word x)(Word y)ret Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals).
assert(Post:(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)(Yaa hp bytes)outer) /\YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(Yaa hp bytes))).
{ split;[intros r Row Past;apply(Safe r(Yhs s b hp r Mem Dom Byte Row));unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbN _ _ _ _ Next')(eq_sym(YbN _ _ _ _ At)))|split;[exact(eq_trans(Qth.reached_byte_order _ _ _ _ Next')(eq_sym(Qth.reached_byte_order _ _ _ _ At)))|rewrite Globals,G;reflexivity]]. }
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
End Qc6O.

Module Qc6P.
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
Import QT Qax QX5 QrK Qdc QJ QN Qfs.
Open Scope N_scope.

Local Definition publication(p:prog 64):=match p with
| Seq(Assign Global k _) (Seq(Call _ f _)_) =>
(bool_decide(k=strlit "journal_n") && bool_decide(f=strlit "htab_set"))%bool
| _=>false end.
Local Definition calls:=Eval vm_compute in fwd_iter 24(Qdc.callees(Yh guestFn_jset)).
Local Definition member f:=List.existsb(fun g=>bool_decide(f=g))calls.
Lemma YdNY {F}(s u v:state 64 F):
code s=Yi ->
reached(Yh guestFn_jset)s YEL u ->
reached(Yh guestFn_jset)s YEL v ->u=v.
Proof.
assert(Closed:List.forallb(YaE publication member)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Path:checked_spine publication member(Yh guestFn_jset)=true)by(vm_compute;reflexivity).
intros C A B;exact(Yble publication member Closed _ s u v YEL Path C eq_refl A B).
Qed.
End Qc6P.

Module Qc6Q.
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
Import QaB QY QT QU QNd QZ QaD Qc6O Qge QcER Qj8 Qay2 QaI QQ QJ Qac QK9 Qc6P Qie QN Qc0 Qad Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem Yg4d {F}(s t:state 64 F)hp tx log tab key val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
aligned 3 hp ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n hp ->Yaj s tx 16 tab ->YyP s tx log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\w2n n<YbC /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\YwP s en hp log /\ YyP en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Slot(Hist & num & Count & CapN & Targets)Run.
set(root:=Yh guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Ycqo root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(Ygez root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(YdNY s z other(proj1 M)Site Reach)as <-.
unfold Yo in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeCZ root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\Yaj s tx off tb)
M H Fit ltac:(lia)J Cap Count T(ex_intro _ 16(conj(or_introl eq_refl)Slot))Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(YdNY s z zz(proj1 M)Site Reach2)as <-.
pose proof Count as N.
destruct(YaB journal_increment(Seq YaWr(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in *.
assert(AtCall:reached root start YaWr u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaB YaWr _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbC)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YdKi s z en tx log hp next n Hist Count H Older D B
ltac:(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite Yq by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(Yj z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yj;rewrite Older;[exact Sl| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc6Q.

Module QbDR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QcLI QgD Qas Qem QY QT QU QZ QaD QaI QQ QD2 QbnM QDw Qab QIR QK9 QclB Qcwq QauU Qc6Q Qar Qaz QaO Qad Qbm QaT Qav Qx8.
Open Scope N_scope.
Import Parameters.

Import Ast.
Theorem Yk6N {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yaj s tx 16 tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->

Yep tx log s ->YyP t tx log.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit & Cover)Run(Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(Yg4d s t hp tx log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia)J Cap T K V A ltac:(lia)TxFit Slot Old Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write & Je).
assert(Hn:Yo en next)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact(proj2 Slot)| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }

apply(YA1 fin t tx log Frame).
refine(Yd86 bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E)Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body Je).
refine(YeCJ s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span)))))Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
Import extra.
Theorem YcaB {F}:Yd88(F:=F).
Proof.
intros s t bs pl rows n bo arr tx log buf cell dir floor extra expr out key value
M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run(Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=Yv item)in *.
assert(Dst:eval s(YC5 TransactionWrite)=Some(ValWord tab))
by(exact(YAZ s "ts" tx 16 tab Ts Slot)).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(YA1 z(set_locals(locals s)z)tx log eq_refl).
exact(Yk6N en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap Slot eq_refl eq_refl eq_refl Q Body
(conj(Yb8 s en eq_refl Links)(YA1 s en tx log eq_refl Old))).
Qed.
End QbDR.

Module Qc6R.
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
Import Qawd QEz QaM Qai Qn0 QJ QIR QbPI QbAp QbDR QN QG Qam QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Theorem YiCG input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo e YfP p ->

child_run YfP p Yr5 bound ->
Yau bound ->

forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->Yep tx log e.
Proof.
intros D start U P Path Head Tail Edge Links.
exact(Yhyt input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links(YcA0 input ctxt s0 k lower D U P YcaB)).
Qed.
End Qc6R.

Module Qbp6.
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
Import Qck3 Qawd Qas Qkg QSN Qau QEz Qiu Qame Qbg Qaj QaN QaM QQ Q5p QakZ QYv Qab Qai Qn0 Qc1 QJ Qaa QN QG QOe QcG Qad Qam Qbl Qtm QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot YeW(strlit "sender")YfP=true.
Proof. vm_compute;reflexivity. Qed.

 

Theorem YbTr input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
Yau m ->
exists p,caller_path(Yfy "price")YfP p(YdF false)m /\
caller_path YeW Yeo e YfP p /\lower<=clock p /\Yau p.
Proof.
intros D start U P(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap)Links.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfy "price")YeW(YdF false)=Some YfP)by(vm_compute;reflexivity).
destruct(Yzh(Yfy "price")YeW _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words).
pose proof(cut_path_reaches _ _ _ _ _ ToAlloc)as R.
pose proof Group as(h & _ & _ & H & _ & Limit & _ & _ & Bg & Tg & _).
destruct(Yo8(mark_bind "sender" "alloc")_ m alloc YB1(w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact H|lia])R eq_refl)as(key0 & Hk & Lh & _).
unfold Yo in Hk;rewrite Hp in Hk;injection Hk as <-.
destruct Im as((hh & sk & hdr & tab & _ & _ & _ & Ord & _) & _).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor ltac:(lia)ltac:(lia)G C)as(Fit & _ & (Live & Bounds & _) & Sc & Keep).
pose proof Live as(stop & _ & _ & Pstop & _ & _ & _ & _ & Bp & Tsp & _).
pose proof(Bounds stop Pstop key 24(or_intror(conj eq_refl eq_refl)))as(_ & _ & KeyEnd).
exists p;split;[exact Head|split;[exact Tail|split;[lia|]]].
assert(Grow:w2n h<=w2n stop)by lia.
refine(YfnZ m p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group(Gap _ _ _ Group)
Margin ltac:(lia) (ex_intro _ h(ex_intro _ stop(conj H(conj Pstop Grow))))
(YbN _ _ _ _ A) (reached_byte_order _ _ _ _ A)_ _ _ Links).
- now rewrite Bp,Bg.
- now rewrite Tsp,Tg.
- intros h0 x Ph Lx Ex Away;unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
rewrite Keep by lia;exact(Words h x H Away Ex).
Qed.
End Qbp6.

Module Qc6S.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QaV0 Qa9R QbnO Qawo.
Import QbnP QaAj QamM.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Import Qn0.
Import Qann QLu.
Import QakZ Qame.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import Qawd QbKR QcC.
Theorem YfnY input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo e YfP p ->
Yau p ->
exists bound,child_run YfP p Yr5 bound /\
caller_path YeW Yeo e Yr5 bound /\Yau bound.
Proof.
intros D start U P(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap)Head Tail Links.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YbTs input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
exact(Ykfl input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs Links).
Qed.
End Qc6S.

Module QTu.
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
Import Qbj5 Qawd QbDQ QgF QbR QeH Qkg Qem QT Qah QU Qau QEz Qan Qame QaU Qaj QaN Qba QaD Qbk QaM QQ Qcs QD2 Q9G QakZ Q3b QQL Qae8 QaV0 QSd QqA QDw Qai Qa9R Qn0 Qaf Qc1 QJ QIR QbZb Qaa QN Qaq QaQw QaeQ QG Qaz Qam QcC.
Import QLS.
Open Scope N_scope.
Definition YEz(start site e:state 64 HostMemory.HostMemory)lower :=
Y7b start site e lower /\
exists pre mid first bs pl rows n bo arr ws cells,
Y2E start pre mid e first lower bs pl rows n bo arr ws cells.

Local Opaque guestAst Yi.

 

Import QK9 Qc6R Qbp6 Qc6S Qg6.
Theorem Yi9K input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
YcB pre bs ->
forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->YyP e tx log.
Proof.
intros D start U P Path Index tx log Ts J.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YbBX start pre m e first lower bs pl rows n bo arr ws cells M
(Yad _ _ _ D)U P Path Index)as Fresh.
destruct(YbTr input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
destruct(YfnY input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(proj2(YiCG input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links tx log Ts J)).
Qed.
End QTu.

Module QcLL.
Import Qam Qaa.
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
Import HostMemory.
Import QaA QgJ QcH Qh0 QbDn Qci Qas QaFA Qkg Qah QEz QX5 Qan Qbu QaD QaaC QaM QQ Qdc QD2 QHU QlC Qn0 Qaf QJ QLS Qno QcLE QcP Qa8 QN Qaq Qar QG QOe Qaz Qad QD6 QcX.
Open Scope N_scope.

Import QRP QeW QQ0 QbX Qn7 Qbb Qbx Qa9 Qcb Qbm QcV Qmu QhW QaL Qcn Qac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YlK1(start e site:S)bs arr:
code e=Yi ->caller_path Yov Ydd site Yeo e ->
(forall prop,YtS e bs prop ->YtS site bs prop) ->
Yaim e site ->
(forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
YdZ start e bs arr ->YdZ start site bs arr.
Proof.
intros Code Tail Rows((h & top & H & Ptr & Grow) & _ & Dom & Byte & _)Keep
(hp & world & item & P & Work & Cache & Place & Gap).
unfold Yo in P;rewrite H in P;injection P as <-.
pose proof Work as(Low & _).
pose proof(Ykw e h world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
specialize Keep with(h:=h).
exists top,world,item;refine(conj Ptr(conj Work(conj _(conj _ _)))).
- refine(Yh4 e site h top world item Cache(proj1 Grow) (Yhoi e site Code Tail)Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold YA in Cell;[|lia].
destruct Seg as[(-> & _)|Sg];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(Ytb _ _ _ Ready _ _ Sg);lia.
- apply(placed_cache_frame e site h world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- intros b len Seg;destruct(Gap b len Seg)as[Old|[New Sep]];[now left|right;split;[exact New|]].
exact(Rows _ Sep).
Qed.

Import QqT QOu QAc Qfs Qax QTu QLS.
End QcLL.

Module QCA.
Import Qab.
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
Import Qbj5 Qawd QbDQ QgF QbR QeH Qkg Qem QT Qah QU Qau QEz Qan Qame QaU Qaj QaN Qba QaD Qbk QaM QQ Qcs QD2 Q9G QakZ Q3b QQL Qae8 QaV0 QSd QqA QDw Qai Qa9R Qn0 Qaf Qc1 QJ QIR QbZb Qaa QN Qaq QaQw QaeQ QG Qaz Qam QcC.
Import QLS.
Open Scope N_scope.
Import QbuK Qc6N QRP Qc6R QbAp QbDR Qbp6 Qg6 QbX Qas.


Import Q1T QvC QeW QcH QcX Qar Qcb Qsf Qawu Qbn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjwC(start e:S)bs pl rows n bo arr tx log buf:
located_cache start e bs pl rows n bo arr tx log buf ->YdZ start e bs arr.
Proof.
intros(Work & world & item & Low & Cache & Place & Gap &
(hp & old & fresh & H & _ & _ & _ & Fit & _ & _ & Block & Tx & _ & Group & _) & _ & Apart).
exists hp,world,item;refine(conj H(conj(Work world(proj1 Cache))(conj _(conj Place _)))).
- exact(Yh4 e e tx hp world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len Seg;destruct(proj2(proj2(Gap b len Seg)))as[Early|Late];[now left|right;split;[exact Late|]].
intros top xs Slots Ready r In c k Sg.
assert(Eq:xs=old).
{ apply(Yt9 e top hp bs _ xs old Slots Block Ready).
intros q I;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
subst xs;exact(Apart hp old fresh H Block Tx Group r(in_or_app _ _ _(or_introl In))b len c k(or_intror Seg)Sg).
Qed.

Theorem Yi9J input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
YcB pre bs ->YdZ start pre bs arr ->
YdZ start e bs arr /\
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Path Index Cache.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof Path as(Root & Fresh & Route & Cut & _ & _ & _ & _ & _ & (cell & InC) & _ & (_ & Cats) & _).
assert(At:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YTw _ _ start pre lower ProofBatch0119.Qawu.transaction_output_observer M Base U P Root Time)
as(other & init & Bo & Init & Ptr0 & To).
pose proof(YbBX start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Index)as LiveIndex.
destruct(YbTr input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)
as(p & Head & Tail & Tp & Live).
pose proof(fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path
(fun tx log buf J Name Active=>prior_cache_allocate start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh
(catalog_entry_prior input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To(Cats cell InC)J Cache)Active)
Head Tail Tp Live)as Price.
destruct(admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p
D U P Path Head Tail Live(YcA0 input ctxt s0 k lower D U P YcaB)Price)
as(tx & log & buf & Ts & J & Located & _).
split;[|exists tx,log,buf;exact(conj Ts(conj J(proj2 Located)))].
exact(YjwC start e bs pl rows n bo arr tx log buf Located).
Qed.

Import QcLL QTu Qn7 QOe QaFA QQ0 Qa8.

Definition Ydg5(start:S)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y2E start pre m env first lower bs pl rows n bo arr ws cells ->
YcB pre bs.

Definition YMO(start site:S)lower bs :=
exists e pl rows n bo arr tx log buf,Y7b start site e lower /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.

Definition Yd9a(start en site:S)lower bs arr:=
(exists e,YEz start site e lower) /\
(Ydg5 start lower ->YdZ start en bs arr ->YdZ start site bs arr /\YMO start site lower bs).

Theorem Yhx3 input ctxt s0 k en m e site first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start en m e first lower bs pl rows n bo arr ws cells ->
caller_path Yov Ydd site(YdF false)m ->
Y7b start site e lower ->
(forall prop,YtS e bs prop ->YtS site bs prop) ->
Yd9a start en site lower bs arr.
Proof.
intros D start U P Index Path Via Rows.
split.
{ exists e;split;[exact Via|exists en,m,first,bs,pl,rows,n,bo,arr,ws,cells;exact Index]. }
intros Links Cache.
destruct(Yi9J input ctxt s0 k en m e first lower bs pl rows n bo arr ws cells
D U P Index(Links en m e first bs pl rows n bo arr ws cells Index)Cache)as(Ready & tx & log & buf & Ts & J & Layout).
split.
2:{ exists e,pl,rows,n,bo,arr,tx,log,buf;split;[exact Via|].
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Keys) & _).
rewrite(Keys(strlit "ts")(or_introl eq_refl)),
(Keys(strlit "journal")(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
exact(conj Ts(conj J Layout)). }
destruct Index as(R & Fresh & PathE & _).
assert(First:first_before YeW Yov(YdF false)=Some Yeo)
by(vm_compute;reflexivity).
destruct(Yzh YeW Yov _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(YY8 _ _ _ _ _ _ Head PathE)as ->.
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & Frame & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Fresh(path_mapped _ _ _ _ M R))as Mm.
exact(YlK1 start e site bs arr(YN _ _(proj1 Mm)_ _(cut_path_reaches _ _ _ _ _ PathE))Tail Rows Frame Keep Ready).
Qed.
End QCA.

Module Qatn.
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
Import QaA QcH Qas QY QNj QaI QdL QD2 QN Qaq Qar Qcb QcX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma Yeft {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ak ws item:
YcR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ycs bs pl rows n bo arr tx log buf(YnD ws item)s ->
Yaj s msg 152 first ->Yaj s msg 160 ak ->w2n first+88<=w2n ak ->
sourceBase<=w2n ws ->YbR s tx ws item ->
exists hp old fresh warm,
Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm /\
(forall r,List.In r((old++fresh)++warm) ->Yat(YnD ws item)r).
Proof.
intros Active(_ & _ & Away) (_ & A) (_ & K)Gap Base Cache.
destruct Active as(hp & old & fresh & warm & H & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj W(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(R & Clear).
exact(conj(YaO s hp r R)Clear).
- intros r I;apply in_app_or in I as[Old|New].
+ refine(Away hp old fresh H Bl Tr _ r Old).
split.
* intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R & Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
* intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
+ assert(Higher:w2n first<=w2n(Yv r)).
{ unfold message_access_rows in W.
inversion W as[|a u aa us U Tail];subst.
inversion Tail as[|b v bb vs V Rest];subst.
inversion Rest;subst.
pose proof(proj2(proj1 U))as E;pose proof(proj2(proj1 V))as E'.
change(Yj s msg 152=panSem.Word(Yv u))in E.
change(Yj s msg 160=panSem.Word(Yv v))in E'.
rewrite A in E;rewrite K in E';injection E as Eq;injection E' as Eq'.
destruct New as[<-|[<-|[]]];[rewrite <-Eq;lia|rewrite <-Eq';lia]. }
intros b k c len J Seg.
pose proof(Ykw s tx ws item Base Cache b k J)as(_ & _ & Bound).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_intror New))))as R.
pose proof(Ytj s hp r c len(YaO s hp r R)Seg).
unfold YS;lia.
Qed.
End Qatn.

Module QaXa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QbT QcH Qos Qh0 Qas QY Qah QU Qb5 QQ QD2 Qbn Qac QN Qaq Qar Qmd Qi4 QaO Qad Qbm QaT QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QlY Qbb QT.
Definition YfnS {F}(s t:state 64 F):=
evaluate(YdR 8 "addr",s)=(None,t) \/
exists ret,evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t).

 
Definition YboA(bs addr:word 64)(extra:word 64->N->Prop):=
(96<=w2n addr /\w2n addr+20<=w2n bs) \/
(w2n addr+20<=dimword 64 /\
forall x,Yct addr 20 x ->exists b l,extra b l /\YA b l x).

Section Reserve.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows n log bo arr builder tx)tx).
Local Abbreviation all_regions := (fun b k=>regular b k \/extra b k).
Local Abbreviation layout := (Ycs bs pl rows n bo arr tx log buf).

Lemma Ygg6(s:state 64 F):
layout extra s ->layout all_regions s.
Proof.
intros(G & Fit & Apart);split;[exact G|split].
- destruct G as(h & _ & _ & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros hp H b k[R|X];[|exact(Fit hp H b k X)].
unfold Yo in H;rewrite P in H;injection H as <-;exact(Bound b k R).
- intros hp old fresh H Bl Tr Gr r I b k c l[R|X];[exact(proj2(proj1 Gr r I)b k c l R)|exact(Apart hp old fresh H Bl Tr Gr r I b k c l X)].
Qed.

Lemma YjCG(s t:state 64 F)addr:
mapped s ->layout extra s ->
YboA bs addr extra ->Ya s(strlit "addr")addr ->YfnS s t ->
layout extra t /\Yb0 all_regions s t.
Proof.
intros M Layout Query Addr Run.
pose proof(proj1 Layout)as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
assert(Site:exists(block:bool)row tab en fin rv,
List.In row(if block then block_rows++[YaC]else tx_rows) /\
record_key_size row=20 /\Yj s(if block then bs else tx)(record_offset row)=Word tab /\
Ya en(strlit "t")tab /\Ya en(strlit "key")addr /\Ya en(strlit "value")(n2w 1) /\
Yl en=Yl s /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin).
{ destruct Run as[TxRun|(ret & BlockRun)].
- set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr TxRun)
as(en & fin & rv & E).
exists false,row,(Yv item),en,fin,rv;exact(conj Member(conj eq_refl(conj(proj2 Slot)E))).
- assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot BlockRun)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
exists true,YaC,(Yv item),en,fin,rv.
exact(conj Member(conj eq_refl(conj(proj2 Slot)(conj T(conj K(conj V(conj Entry(conj Body Exit)))))))). }
destruct Site as(block & row & tab & en & fin & rv & Member & Width & Slot & T & K & V & Entry & Body & Exit).
assert(Ge:layout all_regions en).
{ change(layout all_regions(Yl en));rewrite Entry;exact(Ygg6 s Layout). }
assert(Se:Yj en(if block then bs else tx)(record_offset row)=Word tab)
by(change(Yj(Yl en)(if block then bs else tx)(record_offset row)=Word tab);rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Room:w2n addr+20<=dimword 64)by(destruct Query as[[_ U]|[U _]];lia).
assert(Cover:forall x,Yct addr 20 x ->exists b l,all_regions b l /\YA b l x).
{ intros x Q;destruct Query as[(Low & High)|(_ & Extra)].
2:{ destruct(Extra x Q)as(b & l & R & C);exists b,l;exact(conj(or_intror R)C). }
destruct(Yxd bs pl rows n log bo arr builder tx addr 20 Low High Fit x Q)as(b & l & R & C).
exists b,l;exact(conj(or_introl R)C). }
destruct(YdJj bs pl rows n bo arr tx log buf all_regions en fin block row tab addr(n2w 1)rv
Ge Member Se Me T K V ltac:(rewrite Width;lia)ltac:(rewrite Width;exact Cover)Body)as(Done & Words).
- split.
+ change(layout extra(Yl t));rewrite Exit.
destruct Done as(G & Range & Away);split;[exact G|split].
* intros h P b l X;exact(Range h P b l(or_intror X)).
* intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
+ intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Reserve.

Lemma YdFE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item addr(extra:word 64->N->Prop):
(forall b len,YnD ws item b len ->extra b len) ->
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
YbR s tx ws item ->Yb7 s ws bs ->
YboA bs addr extra ->Ya s(strlit "addr")addr ->YfnS s t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
YbR t tx ws item /\Yb7 t ws bs.
Proof.
intros Incl M Layout Cache Place Query Key Run.
destruct(YjCG bs pl rows n bo arr tx log buf extra s t addr M Layout Query Key Run)as(Next & Keep).
assert(Keys:memaddrs t=memaddrs s /\be t=be s /\FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ destruct Run as[R|(ret & R)];destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _);refine(conj D(conj B _)).
- exact(Yao _ _(proj1 decoder_keeps_ws)(YdR 8 "addr",s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R).
- exact(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R). }
destruct Keys as(Dom & Byte & Gl).
split;[exact Next|split].
- refine(Yh4 s t tx tx ws item Cache(N.le_refl _)Gl Dom Byte _).
+ intros p k a J C;exact(Keep p k a(or_intror(Incl _ _ J))C).
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t ws bs lo hi(Yv item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp & _ & _ & Ptr & _).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;right;right;right;right;right;split;reflexivity.
+ unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QaXa.

Module Qc6T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf8 QcH Qos Qh0 QY QT Qah QQ QD2 Q1u QaXa QN Qaq Qar Qmd Qaz QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma Yhe4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item rv(extra:word 64->N->Prop):
(forall b len,YnD ws item b len ->extra b len) ->
let key:=YE bs in
mapped s ->Ycs bs pl rows n bo arr tx log buf extra s ->
YbR s tx ws item ->Yb7 s ws bs ->
(forall b len,YV item b len -> w2n b+len<=w2n bs \/w2n key+64<=w2n b) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf extra t /\
YbR t tx ws item /\Yb7 t ws bs.
Proof.
intros Incl key M Layout Cache Place Gap K Low High Run.
pose proof(Ygg6 bs pl rows n bo arr tx log buf extra s Layout)as Full.
destruct(YctY bs pl rows n bo arr tx log buf _ s t rv M Full
(or_introl(active_key_region bs pl rows n bo arr tx log _))K Low High Run)as(Done & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- destruct Done as(G & Range & Away);split;[exact G|split].
+ intros h P b l X;exact(Range h P b l(or_intror X)).
+ intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
- pose proof Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
+ refine(Yh4 s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
* exact(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_get_code,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t Run).
* intros b len a J C;apply(Keep b len a(or_intror(Incl _ _ J))C).
fold key;destruct C as[L R];destruct J as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);lia].
+ exists lo,hi;split;[exact Min|].
apply(Yrp s t ws bs lo hi(Yv item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp & _ & _ & Ptr & _).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
* left;left;right;right;right;right;right;split;reflexivity.
* unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
* fold key;lia.
Qed.
End Qc6T.

Module Qc6U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QDX QcH Qos Qh0 Qcp Qas QY QT Qah QNj Qlj QD2 QHU Qai Qaf QJ Qcn Qcm Qaa QN Qar QG Qmd Qcb QfN QfW QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YlsF input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item(extra:word 64->N->Prop):
(forall b len,YnD ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
Yba start ws ->YbR s tx ws item ->Yb7 s ws bs ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
YbR t tx ws item /\Yb7 t ws bs.
Proof.
intros Incl D start Sys At U P Layout(Sp & _ & _ & nib & K & Low)Cache Place Run Cut.
pose proof Layout as((hp & old & fresh & Ptr & Al & Hi & BT & TH & _) & Bounds & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Site)as C.
pose proof(eq_trans(YjS input ctxt s0 k sys _ s D Sys At)K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(YjH s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia)ltac:(lia)U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- destruct(Yhk after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
pose proof(Yd8A input ctxt s0 k sys s t lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)rv
D Sys At U P(proj1 Layout)ltac:(lia)Run Cut)as Group.
refine(YYc s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia)Dom Byte _).
intros;apply Keep;lia.
- split.
+ refine(Yh4 s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
* exact(Yao _ _(proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity)_ t Run).
* intros b len a J[L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_ & _ & Bound).
apply Keep;[|lia]. destruct J as[(-> & _)|Seg];[lia|].
pose proof(Ytj s tx item b len(YaO _ _ _ Ready)Seg);lia.
+ exists lo,hi;split;[exact Min|].
apply(Yrp s t ws bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End Qc6U.

Module Qc6V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcH Qh0 Qcp QT QU Qaj QQ QD2 Qab Qai Qip QJ QaW Qcn Qac QaXa Qc6U Qaa QN QG QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Ylsy input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv(extra:word 64->N->Prop):
(forall b len,YnD ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra st ->
Yba start ws ->YbR st tx ws item ->Yb7 st ws bs ->
Ya st(strlit "addr")target ->YboA bs target extra ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ycs bs pl rows n bo arr tx log buf extra last /\
YbR last tx ws item /\Yb7 last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf extra u /\
YbR u tx ws item /\Yb7 u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(YoL _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(Packet(Yl last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(Yl en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct MarkG as(L & C & B).
pose proof(YdFE en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key(or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(Yl before));rewrite Next;exact Fin).
pose proof(YaN _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw & Cw & Bw).
change(Packet(Yl last));rewrite Exit.
exact(YlsF input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl
D Sys(Yn _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
End Qc6V.

Module Qcwr.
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
Import QdV QbX QgJ QcH Qos Qh0 Qas QY QT Qah Qxw QU Qau QBs Qaj Qb4 QN9 QQ QKg QD2 QHU Qab Qai Qc8 QJ QaW Qcn Qac Qc6T Qc6V QaXa Qbs QbO3 Qaa QN Qar QG Qmd Qaz QcX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YdR8 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(extra:word 64->N->Prop):
(forall b len,YnD world item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
Yba start world ->YbR ex tx world item ->Yb7 ex world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
Ycs bs pl rows n bo arr tx log buf extra ex ->
Ya ex(strlit "addr")target ->YboA bs target extra ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
Ycs bs pl rows n bo arr tx log buf extra ef /\
YbR ef tx world item /\Yb7 ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Bs Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yad _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(Ybrp _ _ _ _ target ev(reached_root _ ex)(proj1 Mex)KeyEx Call)
as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf extra u /\
YbR u tx world item /\Yb7 u world bs).
assert(Step:forall x y,mapped x ->Packet x ->Ya x(strlit "addr")target ->
evaluate(YdR 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx(L & C & Q)A R.
exact(YdFE x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A(or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(Yl mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(YP _ _ _ _ Mark Mm)as Ma.
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & m & Ent2 & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(Yxt _ _ after result target value AfterAt(proj1 Ma)AddrA After)
as[Hit|(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final)].
- change(Packet(Yl result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(Yl second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout & Ready & Place).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(YcW second st None _ _ Second)as(pc & l & sh & v & m & Ent2 & Ev & Eq & Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaN _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(Yl result));rewrite Final.
exact(Ylsy input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl
D At(Yn _ _ _ _ _ _ SiteEx St)U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr & Cr & Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2 & old2 & fresh2 & Ptr2 & Al2 & Hi2 & Fit2 & TFit2 & B2 & _).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next & Hn & Span2 & Ts2 & Dom & Byte & Keep).
pose proof(Yn _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(Yn _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(YWr start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B2,<-Bs;exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1 Ms)eq_refl SiteM)). }
assert(Gl:YaV lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ apply(Yab5 result lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(YmH input ctxt s0 k sys _ lookup D At SiteM)as(owner2 & B3 & Buf).
pose proof Gl as(h3 & o3 & f3 & _ & _ & _ & _ & _ & BG & _);rewrite BG in B3;injection B3 as <-.
pose proof(YYc result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn(proj1 Span2)Dom Byte(fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer SiteM)).
rewrite(Yao _ _(proj1 decoder_keeps_ws) (Ymp(Yh guestFn_get_account_optional),after)
(proj1 Ma)ltac:(vm_compute;reflexivity)_ result After).
symmetry;exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer(Yn _ _ _ _ _ _ SiteEx AfterAt))). }
assert(Cl:YbR lookup tx world item).
{ refine(YDK result lookup tx tx world item Cr(N.le_refl _)Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:Yb7 lookup world bs).
{ destruct Pr as(lo & hi & Min & Forest).
pose proof Forest as(tab0 & _ & _ & _ & _ & Eq & End & _).
pose proof Cr as(_ & (_ & Slot) & _ & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp result lookup world bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia. }
pose proof(Yhe4 lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl(path_mapped _ _ _ _ M CodeAt)
Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(Yl ef));rewrite Ef;exact Fin.
Qed.

Theorem Ylsr input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
Yba start world ->YbR ex tx world item ->Yb7 ex world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
Ycs bs pl rows n bo arr tx log buf(YnD world item)ex ->
Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
Ycs bs pl rows n bo arr tx log buf(YnD world item)ef /\
YbR ef tx world item /\Yb7 ef world bs.
Proof.
intros D start At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key Low High Call.
exact(YdR8 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev
(YnD world item) (fun _ _ H=>H)D At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key
(or_introl(conj Low High))Call).
Qed.
End Qcwr.

Module QdGe.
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
Import QcH Qh0 Qas QT Qb7 Qau QaQt Qaj QaD QQ QD2 Qai Qc1 QJ Qcn QvC QeW QN Qaq Qar QG Qaz QcX.
Import Qad QjX.
Import QN9 Qaf Qac Qah Qan.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Theorem Ylsx input ctxt s0 k sys m lower bs bo arr pl rows n cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YbO sys bo arr pl rows n bs cell ->
YdZ start sys bs arr ->
evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR m tx world item /\Yb7 m world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
Ycs bs pl rows n bo arr tx log buf(YnD world item)m.

Proof.
intros D start U P At Time Cat Cache Fresh.
pose proof Cat as((B & _ & _ & Low & End & _) & _ &
(hp & log & buf & items & r & H & J & Kb & Al & AB & Space & Bind & Group & Unique & Bounds & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YiR5 start sys m lower bs pl rows n bo arr log(BuilderKeyBuffer buf)M Base Site U P Time Fresh
ltac:(lia)B(ex_intro _ hp(ex_intro _ items(conj H(conj Bind(conj Group(conj Unique Bounds)))))))as(tx & Active).
exists tx,log,buf;split.
{ pose proof Active as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YtK start sys m lower M Base Site U P Time Fresh)as(v & Hv & Tv & _).
unfold Yo in H,Hv;rewrite H in Hv;injection Hv as <-;rewrite Ts in Tv;injection Tv as <-.
destruct Cat as(_ & _ & _ & hh & dir & parts & records & zones & kb & floor & _ & _ & _ & _ & _ & Span & _);lia. }
split;[exact J|split;[exact Kb|]].
destruct(prior_cache_allocate start sys m lower bs pl rows n bo arr tx log buf M Base U P Site Time Fresh
(Yltr input ctxt s0 k sys lower bs bo arr pl rows n cell log D U P At Time Cat J Cache)Active)as(world & item & Work & Ready & Place & Gap & Layout).
exists world,item;refine(conj Work(conj _(conj Ready(conj Place(conj _ Layout))))).
2:{ intros b len Seg;destruct(Gap b len Seg)as(K & J0 & A & _);exact(conj K(conj J0 A)). }
destruct(fresh_tx_site_heap start sys Qc1.fresh_tx_call M Base eq_refl Site)
as(h & Ptr & Low0 & High0 & Align).
destruct(YtK start sys m lower M Base Site U P Time Fresh)as(v & Hv & Tv & _ & Dom & Byte & Words).
pose proof Active as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
unfold Yo in Hv;rewrite Ptr in Hv;injection Hv as <-;rewrite Ts in Tv;injection Tv as <-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(YDK m sys tx tx world item Ready(N.le_refl _) (eq_sym Dom)(eq_sym Byte)_ _).
- symmetry;exact(Yao _ _(proj1 YaHo)(Qc1.fresh_tx_call,sys)
(YN _ _(proj1 M)_ _ Site)(proj2 YaHo)_ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
End QdGe.

Module Qato.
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
Import Qh0 QT QU Qb7 Qau QQZ Qaj QaD QI8 QQ QD2 Qab Qai Qc1 QJ Qir Qcn QeW Qcwr QdGe Qbs QN Qaq Qar QG Qaz Qn4 Qpo Qpr QcX.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yfcy input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
lower<=clock ef ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->
QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->
evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(panSem.Return ev),ef) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Y2q mid ->
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR(set_var(strlit "code")ev(set_locals(locals mid)ef))tx world item /\Yb7(set_var(strlit "code")ev(set_locals(locals mid)ef))world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
Ycs bs pl rows n bo arr tx log buf(YnD world item)(set_var(strlit "code")ev(set_locals(locals mid)ef)).

Proof.
intros D start At U P Cut Time Cat Cache Lo Fresh Ent Call Rmid.
pose proof(proj1(proj1 Cat))as Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yad _ _ _ D)as Bs0.
pose proof(YP _ _ _ _ Fresh Ms)as Mm.
destruct(YcPW mid ls rt(proj1 Mm)Ent)as(target & Key & KeyEx).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(YcW sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YaSc start sys target(proj1 M)At KeyS)as(g & Member & Actual).
destruct(Yd1c start sys g M Bs0 At Member)as(ptr & G & TLo & _);rewrite Actual in G;injection G as <-.
destruct(Y7Y input ctxt s0 k sys target D At KeyS)as(owner0 & B & THi);rewrite Bs in B;injection B as <-.
assert(SiteEx:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)(set_locals ls(dec_clock mid))).
{ eapply reached_child;[exact Rmid|change Y2q with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YkT);exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]. }
destruct(Ylsx input ctxt s0 k sys mid lower bs bo arr pl rows n cell
D U P At Cut Cat Cache Fresh)as(tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Ready & Place & Gap & Layout).
pose proof(Ylsr input ctxt s0 k sys(set_locals ls(dec_clock mid))ef lower bs pl rows n bo arr tx log buf world item target ev
D At SiteEx U P Time Bs Lo EndTx Work Ready Place(fun b len I=>proj1(Gap b len I))Layout KeyEx
ltac:(unfold sourceBase in TLo;lia)ltac:(lia)Call)as(L & C & Q).
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;exact(conj Work(conj OriginCache(conj C(conj Q(conj Gap L))))).
Qed.
End Qato.

Module Qate.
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
Import QaB Qh0 QT Qb7 QaD QD2 Qai Qaf Qc1 QJ QaW Qir Qcn Qac QeW Qato Qgh QN Qaq Qar QG Qaz Qn4 Qam QcX.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YlsB input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys YkT ready /\
evaluate(YkT,ready)=(Some(panSem.Return ret),last) /\Yl fin=Yl last /\lower<=clock last /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR ready tx world item /\Yb7 ready world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
Ycs bs pl rows n bo arr tx log buf(YnD world item)ready.

Proof.
intros D start At U P Cut Run Cat Cache Lo.
pose proof(evaluate_clock _ _ _ _ Run)as Time.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
pose proof Run as SeqRun.
change(evaluate(Seq Qc1.fresh_tx_call Y2q,sys)=(Some(panSem.Return ret),fin))in SeqRun.
destruct(YaB Qc1.fresh_tx_call _ _ _ _ eq_refl SeqRun)as(mid & Fresh & Tail).
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y2q mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YkT,mid)=(Some(panSem.Return ret),fin))in Tail.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ Mid)Fn Look)as ->.
assert(Tick:clock mid<>0).
{ intro Z;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite Args,Look,Z in Tail;discriminate Tail. }
pose proof(YaN _ _ _ _ SiteEx)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(YaN _ _ _ _ Post)as E;rewrite Run,Running in E;cbn[snd]in E.
exists(set_var(strlit "code")ev(set_locals(locals mid)ef)),last;split;[exact Post|split;[exact Running|split;[exact Exit|split;[lia|]]]].
exact(Yfcy input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia)ltac:(lia)Cat Cache Lo Fresh(ex_intro _ vs(conj Args(conj Look Tick)))Call Mid).
Qed.
End Qate.

Module Qap7.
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
Import QaA QjB Qos Qh0 Qas QY QT Qah QNj QMu QU Qb7 QbH Qau Qax Qan Qbg Qaj QaD QN9 QQ Qdy QHU Qab Qai QJ Qir Qcn Qac QgK Qatn QeW Qate QRY Qaa QN Qaq Qar QG Qmd Qaz QQg QRl Qad Qbo Qcb QCt QcX.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")Ynx YkT=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfcz input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists wrapper end_ msg fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return ret),end_) /\Yl fin=Yl end_ /\
lower<=clock end_ /\Ya wrapper(strlit "m")msg /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR wrapper tx world item /\Yb7 wrapper world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
YbB wrapper world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(YlsB input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(ready & last & Ready & Ext & Exit & Time & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Place & Gap & Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(YafW YFr YkT Yg0 ready last ret returning_system_constructor_path Ext)
as(wrapper & end_ & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & BT & TF & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.

pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Yada input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(Y3n ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YaHT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(YYc ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia)Dom Byte(fun a _ H=>Keep a H))as New.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:YbR wrapper tx world item).
{ refine(YDK ready wrapper tx tx world item Cached(N.le_refl _)Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Cached as(_ & (_ & Slot) & _ & Room & R).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:Yb7 wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp ready wrapper world bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(Ykw ready tx world item Base Cached)as Fit.
exists wrapper,end_,msg,hp,first;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold YS;lia.
- intros kb Small;split.
+ exists next;refine(conj Hn(conj Aln(conj _(conj Base _))));[lia|].
exact(Yh4 wrapper wrapper tx next world item Cw ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
+ split.
* intros b len Jb;unfold YS;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
* split.
-- intros b len Jb;unfold YS;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(Ytj ready tx item b len(YaO _ _ _ R)Seg);lia.
-- exact(Yeft wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End Qap7.

Module Q3v.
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
Import QbX QaA QcH QjB Qos Qh0 QY QN9 QdL Qaq Qar Qad Qbo QcX.
Open Scope N_scope.

Lemma YcsD {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YcR s bs pl rows n bo arr tx log builder msg fence first ->
YaV s bs pl rows n bo arr tx log builder.
Proof.
intros(hp & old & fresh & warm & H & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh;split;[exact H|split;[exact Al|split;[exact Cap|split;[exact BT|split;[lia|]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|]]]].
split;[rewrite map_app in ND;exact(NoDup_app_remove_r _ _ ND)|].
split;[|intros b k O;exact(Bounds b k(or_introl O))].
split.
- intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R & Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
- intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
Qed.

Lemma Ybiw {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
table_heap_frame x y hp stop ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C[H Ptr Al Bounds Bs Ts D B Keep]Ws.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yh4 x y hp stop ws item Ready(proj1 Bounds)Ws D B _).
intros base len a R W;apply Keep.
pose proof(Ykw x hp ws item Low Ready base len R);unfold YA in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(Yqk x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B _).
intros a Cell;apply Keep;exact(Ysq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma placed_cache_frame {F}(s t:state 64 F)hp stop tx bs ws item:
table_heap_frame s t hp stop ->w2n tx<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YbR s tx ws item ->Yb7 s ws bs ->w2n bs<=w2n tx ->
YbR t tx ws item /\Yb7 t ws bs.
Proof.
intros[H Ptr Al Bounds Bs Ts D B Keep]Limit W Ready(lo & hi & Min & Forest)Low.
split.
- refine(YDK s t tx tx ws item Ready(N.le_refl _)D B W _).
intros;apply Keep;lia.
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
destruct Ready as(_ & (_ & Slot) & _ & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t ws bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End Q3v.

Module Qat0.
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
Import QaA QjB Qos Qh0 Qas QY QT Qah QNj QMu QU Qb7 QbH Qau Qax Qan Qbg Qaj QaD QN9 QQ Qdy QHU Qab QJ Qir Qcn Qac QgK Qatn QeW Qate QRY Qaa QN Qaq Qar QG Qmd QQg QRl Qad Qbo Qcb QCt QcX.
Import QcH.
Import Qaz.
Import QaW.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import option.
Import asm.
Import list.
Import alist.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import QbD QU.
Import Qdy QaZ.
Import QQ.
Import Qbz.
Import QjX Qaz.
Import QaW.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QBs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import asm.
Import Qdy.
Import Qir Qc1.
Import Qaz.
Import QaW.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import QjX.
Import asm.
Import QbX QgJ Qb4 QBs Qui.
Import QaW.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qaz.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import Qcp.
Import QgJ.
Import QDX Qrx Qip.
Import asm.
Import Qbs.
Import Qn4.
Import alist.
Import QDX Qip.
Import QKt.
Import QaN QQZ Qato Qap7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")Ynx YkT=true.
Proof. vm_compute;reflexivity. Qed.

Import QaI.

 
Theorem YgFc input ctxt s0 k sys wrapper lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 wrapper ->lower<=clock wrapper ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists msg fence first,Ya wrapper(strlit "m")msg /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR wrapper tx world item /\Yb7 wrapper world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
YbB wrapper world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
Yaj wrapper msg 152 first.
Proof.
intros D start At U P W Tw Cat Cache Lo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydcb sys wrapper(proj1 Ms)W)as(mid & ls & rt & ev & ef & Fresh & Ent & Call & Rmid & Ready & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)ef))in *.
assert(Time:lower<=clock ef).
{ pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route))as K;change(clock wrapper<=clock ef)in K;lia. }
pose proof(YaH _ _ _ _ W)as Tsys.
destruct(Yfcy input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia)Time Cat Cache Lo Fresh Ent Call Rmid)
as(tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Place & Gap & Layout).
fold ready in Cached,Place,Layout.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & BT & TF & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.

destruct(Yada input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(Y3n ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YaHT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(YYc ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia)Dom Byte(fun a _ H=>Keep a H))as New.
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:YbR wrapper tx world item).
{ refine(YDK ready wrapper tx tx world item Cached(N.le_refl _)Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Cached as(_ & (_ & Slot) & _ & Room & R).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:Yb7 wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp ready wrapper world bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(Ykw ready tx world item Base Cached)as Fit.
exists msg,hp,first;split;[exact Name|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold YS;lia.
- split;[|exact P1].
intros kb Small;split.
+ exists next;refine(conj Hn(conj Aln(conj _(conj Base _))));[lia|].
exact(Yh4 wrapper wrapper tx next world item Cw ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
+ split.
* intros b len Jb;unfold YS;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
* split.
-- intros b len Jb;unfold YS;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(Ytj ready tx item b len(YaO _ _ _ R)Seg);lia.
-- exact(Yeft wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End Qat0.

Module Q98.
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
Import QaA QlV QjB QcP QaG QaR QwS Qad Qcb.
Open Scope N_scope.

 
Lemma YeJC {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
YcR s bs pl rows n bo arr tx log builder msg fence first ->
YZ s bs tx msg fence first owns ->
YaR s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(hp & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->Ybb s hp r).
{ intros r I;exact(YaO s hp r(proj1(proj1 Group r I))). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->Ybb s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(Yr0 s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(Yr0 s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(Yr0 s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst os fs ws.
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;exact(conj(proj1(proj1 Group r I))(proj2(proj1 G r I))).
Qed.

Lemma YcX3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first world item kb:
YcR s bs pl rows n bo arr tx log builder msg fence first ->
YbB s world item kb bs pl rows n bo arr tx log builder msg fence first ->
YaR s bs tx msg fence first
(Yma world item bs pl rows n bo arr tx log builder fence first).
Proof.
intros Active Prefix.
exact(YeJC s bs pl rows n bo arr tx log builder msg fence first _ Active
(YDR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)).
Qed.
End Q98.

Module Qavg.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qos Qh0 QY Qah Qb1 QYN QaJ9 QaEW QZ Qap QN9 QQ Qai QfU Qaf QJ QcP Qaa QN Qar QG Qmd QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YaTC {F}(s t:state 64 F)tx bs world item:
YbR s tx world item ->Yb7 s world bs ->w2n bs<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
YbR t tx world item /\Yb7 t world bs.
Proof.
intros C(lo & hi & Min & Forest)Low D B W Keep.
split;[exact(YDK s t tx tx world item C(N.le_refl _)D B W Keep)|].
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
destruct C as(_ & (_ & Slot) & _ & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia.
Qed.

Lemma Yce5 {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv world item:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=panSem.Word msg ->reached YaF en Yfn s ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->
YbR s tx world item ->Yb7 s world bs ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaR t bs tx msg fence first owns /\YbR t tx world item /\Yb7 t world bs.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G C Place Run Time.
split;[exact(YbGU start en s t lower child bs tx msg fence first owns rv M B U P Root Ev Cells Fr Link At Reg G Run Time)|].
destruct G as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(YaTC s t tx bs world item C Place ltac:(lia)D Byte _ _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (Yfn,s)
(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))ltac:(vm_compute;reflexivity)_ t Run).
- intros a _ End;change(w2n h<=scratchStart)in Max.
refine(YRT start en s t lower child msg rv a M B U P Root Ev Cells Fr Link At ltac:(lia)_ _ Run Time);
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qavg.

Module QcLM.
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
Import QaA Qas QD2 Q3v QcP Qar Qad Qcb.
Open Scope N_scope.

 
Lemma YeJx {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop):
(forall b k,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->
YaR s bs tx msg fence first owns ->
Ycs bs pl rows n bo arr tx log buf owns s.
Proof.
intros Incl(hp & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
set(regular:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Group:YdC s hp regular((old++fresh)++warm)).
{ split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Clear).
split;[exact R|intros b k c len J;exact(Clear b k c len(Incl _ _ J))]. }
split.
- apply(YcsD s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj Group(conj ND _))))))))))))))).
intros b len O;exact(Bounds b len(Incl _ _ O)).
- split.
+ intros h H b len O;unfold Yo in H;rewrite Ptr in H;injection H as <-;exact(Bounds b len O).
+ intros h os fs H O F' Other r I b k c len X.
assert(Sub:YdC s hp regular(old++fresh)).
{ split.
- intros x J;apply(proj1 Group);apply in_or_app;now left.
- intros x y X0 Y;apply(proj2 Group);apply in_or_app;now left. }
destruct(Ypk s hp h bs tx _ _ old fresh os fs regular _ Bl Tr Sub O F' Other)as(<- & <-).
exact(proj2(proj1 G r(in_or_app _ _ _(or_introl I)))b k c len X).
Qed.
End QcLM.

Module QbZc.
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
Import QbT QlV Qh0 Qas QT QU QPB QVo Qan Qa6 Qai QfU QJ QaW Qcn QaA QcH QaXa QcLM Qcwr QcP Qaa QN Qaq Qar QG Qaz Qbm QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YfQV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,YnD world item b len ->owns b len) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->
reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yah bs tx ->w2n YF<=w2n bs ->
Yba start world ->YbR ex tx world item ->Yb7 ex world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaR ef bs tx msg fence first owns /\
(forall a,Ykd dispatch msg a ->memory ef a=memory ex a) /\
YbR ef tx world item /\Yb7 ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo & EndTx).
destruct(YafK input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post & Keep).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaN _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(YeJx ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(YdR8 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_ & Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem YiwA input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=Yma world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->
reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yah bs tx ->w2n YF<=w2n bs ->
Yba start world ->YbR ex tx world item ->Yb7 ex world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaR ef bs tx msg fence first owns /\
(forall a,Ykd dispatch msg a ->memory ef a=memory ex a) /\
YbR ef tx world item /\Yb7 ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo & EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A.
destruct(Yxd bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b & len & R & C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(YfQV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QbZc.

Module QclE.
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
Import alignment.
Import QlV Qh0 Qas QT QU QU9 QaoK QbC Qan Qaj QQ Qa6 Qab Qai QfU Qarl QJ Qcn Qac QbZc QcP Qaa QN Qar QG QAg Qaz QcX.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem Yiol input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let builder:=BuilderKeyBuffer buf in
let base:=Yma world item bs pl rows n bo arr tx log builder fence first in
let owns:=Yag base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start world ->YbR warmed tx world item ->Yb7 warmed world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR warmed bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\
YaR post bs tx msg fence first owns /\YbR post tx world item /\Yb7 post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YfQV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Call)as(End & _ & Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QclE.

Module QclF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlV Qh0 QCy Qas QY QT Qah Qb1 Qkj QU QPB Qm7 Qy7 Qce Q57 Qan QZ Qap Qaj QaI QQ Qa6 Qab Qai Qjn QfU Qaf QJ Qcn Qac QbZc QcP QKy Qaa QN Qaq QiN Qar QG Qaz Qn4 QMt QcX.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.

Theorem Yiv5 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->
Yc8 en child msg ->YfK en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start world ->YbR en tx world item ->Yb7 en world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR en bs tx msg fence first owns ->
Yah bs tx ->w2n YF<=w2n bs ->
Yf0 en(child+n2w 168)%w ->
evaluate(YaF,en)=(Ydq false rv,ended) ->
exists gate z,reached YaF en Ye3 gate /\
evaluate(Ye3,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z /\
Yc8 gate child msg /\YaR gate bs tx msg fence first owns /\
YbR gate tx world item /\Yb7 gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _)
(proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & At & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _).
rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)At Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaR ex bs tx msg fence first owns)
by(change(YaR(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbR ex tx world item)
by(change(YbR(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Yb7 ex world bs)by(change(Yb7(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
destruct(YiwA input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)
as(Ge & Word & Ce & Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split.
- rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+ right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+ left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaR(Yl gate)bs tx msg fence first owns /\
YbR(Yl gate)tx world item /\Yb7(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QclF.

Module QdGf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbT QY QU QU9 QsF QaA3 QZ Qap QaI QQ QaTG QJ Qac QcP QN Qaq QbR6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Theorem YiLZ {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 tab ->Yj copied msg 152=Word tab ->YaR copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h & _ & _ & _ & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->YA b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(Yaah fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YbGV copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_ & _ & Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(YcFk u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)
as(_ & _ & Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End QdGf.

Module QcLN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlV QcH Qos Qh0 Qas QY Qah Qkj QU Qawj QU9 QaoK QsF QbC Qap Qbg QaI QQ Qab Qbq Qbn QJ Qac QdGf QcP QKy Qaa QN Qaq Qar Qmd Qad QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YfhV {F}(gate copied last:state 64 F)child bs pl rows n bo arr tx log buf msg fence first world item key stop:
let base:=Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base key stop in
mapped gate -> YG child -> YaR gate bs tx msg fence first base ->
Yc8 gate child msg -> YbR gate tx world item ->Yb7 gate world bs ->
reached Ye3 gate Yj8 copied ->Ya copied(strlit "daddr")key ->
aligned 3 key ->w2n key+24<=w2n stop ->YbdL gate copied key stop ->
YaR copied bs tx msg fence first owns ->evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
YbR warmed tx world item /\Yb7 warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)
by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YiLZ copied last child tab key bs tx msg fence first owns
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto)
(or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(Yn _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp & _ & Keep).
destruct Group as(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Both:forall b len a,base b len ->YA b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold YA in C;lia. }
split.
- refine(Yh4 gate warmed tx tx world item Cache(N.le_refl _)_
(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site)_).
+ exact(proj2(Yam _ _(proj1 decoder_keeps_ws)Ye3 gate _ warmed(proj1 Mg)ltac:(vm_compute;reflexivity)Site)).
+ intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_ & (_ & SlotW) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(t & _ & _ & _ & _ & E & End & _).
unfold Yj in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp gate warmed world bs lo hi(Yv item)Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcLN.

Module QawT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlV Qh0 QCy Qas QT Qah Qb1 Qkj QawZ Qau QbC Qayj Qan QZ Qap Qaj QaI QQ Qa6 Qab Qai Qjn QfU Q4B Qaf Qarl QJ QaW Qcn Qac Qavg QclE QclF QcLN QcP Qaa QN QiN Qar QG Qmd Qaz QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiwJ input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->
Yc8 en child msg ->YfK en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start world ->YbR en tx world item ->Yb7 en world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR en bs tx msg fence first owns ->
Yah bs tx ->w2n YF<=w2n bs ->
Yf0 en(child+n2w 168)%w ->
evaluate(YaF,en)=(Ydq false rv,ended) ->
YaR ended bs tx msg fence first owns /\YbR ended tx world item /\Yb7 ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(Yiv5 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate & end_ & At & Ret & Exit & Hw & G & C & Pl).
change(YaR(Yl ended)bs tx msg fence first base /\
YbR(Yl ended)tx world item /\Yb7(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab & Ev & _).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YG6 gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_ & Next & End)|(arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Next & End)].
- exact(Yce5 start en gate end_ lower child bs tx msg fence first base rv world item
M(Yad _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(YfhV gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Cw & Pw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yiol input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gp & Cp & Pp).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yag base key stop).
pose proof(YaGz en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YnU,post)
(YN _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YaTC post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz & Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(Yce5 start en arm end_ lower child bs tx msg fence first base rv world item
M(Yad _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+ change(YaR(Yl arm)bs tx msg fence first base);rewrite E.
exact(YzY z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+ change(YbR(Yl arm)tx world item);now rewrite E.
+ change(Yb7(Yl arm)world bs);now rewrite E.
Qed.
End QawT.

Module Qaxz.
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
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ygua {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item kb:
mapped s ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->
Yg4 s msg te ->YfK s msg bs ->Yc8 s child msg ->
YcR s bs pl rows n bo arr tx log builder msg fence first ->
YbR s tx ws item ->Yb7 s ws bs ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
YAL false s s t(ValWord child) \/
exists raised dispatch ended finish rv,
reached Yax s YaF dispatch /\
evaluate(YaF,dispatch)=(Ydq raised rv,ended) /\
(YAL raised s finish t(ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
Yl finish=Yl ended /\
YbR dispatch tx ws item /\Yb7 dispatch ws bs /\
YbB dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first /\
YaR dispatch bs tx msg fence first
(Yma ws item bs pl rows n bo arr tx log builder fence first) /\
YcR dispatch bs pl rows n bo arr tx log builder msg fence first /\
YfK dispatch msg bs /\Yc8 dispatch child msg /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
Yaj dispatch child 112 msg /\
exists depth,reached Yax s preparation s /\
reached preparation s YaX depth /\Yx depth=Yx s /\
reached YaX depth YaF dispatch /\
Yx dispatch=Yx s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
destruct(YaWq s t(ValWord child)(proj1 M)Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)].
{ left;exact Skip. }
right.
pose proof(Yn _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Yca depth child 112 Md Record);[lia|reflexivity]).
destruct(YO5 raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(Yn _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Ready & Pl).
pose proof(Ybiw s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(YBJ s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YcX3 dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold YfK,Yj in *;now rewrite Data|split].
- unfold Yc8,Yj in *;now rewrite G,Data.
- split;[now rewrite G|].
split.
+ change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+ exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yx;now rewrite Data,G.
Qed.
End Qaxz.

Module Qaxb.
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
Import QaA QlV QjB Qh0 QCy Qas QY QT Qb1 Qkj Qau Qan QZ Qbg Qaj QFx QQ QaQ Qa6 Qfc Qyu QmN Qab Qai Qbq QJ Qcn Qac Qavg Q98 QawT Qaxz QcP Qft Qaa QN QiN Qar QG Qaz QcX.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent Yi.

Theorem Ykfc input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma ws item bs pl rows n bo arr tx log builder fence first in
YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start ws ->YbR s tx ws item ->Yb7 s ws bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YAL true s finish t(ValWord child)) \/
exists post,reached Yax s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
YaR post bs tx msg fence first owns /\YbR post tx ws item /\Yb7 post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
YaR finish bs tx msg fence first owns ->
YbR finish tx ws item ->Yb7 finish ws bs ->
YAL false s finish t(ValWord child) ->
exists post,reached Yax s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
YaR post bs tx msg fence first owns /\YbR post tx ws item /\Yb7 post ws bs).
{ intros finish Domain Byte G C Pl(post & At & Eq & Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(Ya6W finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h & _ & _ & _ & _ & _ & _ & BT & _).
refine(YaTC finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(Ygua s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb
Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised & dispatch & ended & finish & rv & Path & Eval & (Exit & Outcome) &
Data & Cached & Pl & _ & Own & Active & Args & Handle & Ev & Slot & depth & Prep & ToDepth & Prefix & At & DispatchData)].
- right;exact(Ready s eq_refl eq_refl(YcX3 s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)
Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:Yf0 dispatch(child+n2w 168)%w).
{ apply(Yue start s depth dispatch lower child _ M
(Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(YiwJ input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G & C & Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
refine(Ready finish _ _ _ _ _ Exit).
+ change(memaddrs(Yl finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+ change(be(Yl finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+ change(YaR(Yl finish)bs tx msg fence first owns);now rewrite Data.
+ change(YbR(Yl finish)tx ws item);now rewrite Data.
+ change(Yb7(Yl finish)ws bs);now rewrite Data.
Qed.
End Qaxb.

Module Qaxc.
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
Import QaA QlV QjB Qh0 Qci QCy Qas QjN QY QT Qkj Qan QZ Qbg QFx QaM QaQ QAf Qa6 QzA QVs Qfc QmN Qai QhJ Qaf QJ Qcn Qac Qavg Qaxb QcP Qcl Qft QhL Qaa QN Qar QY3 QG Qaz Qad Qbl Qae QcX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yjql input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma ws item bs pl rows n bo arr tx log builder fence first in
YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start ws ->YbR s tx ws item ->Yb7 s ws bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YAL true s finish t(ValWord child)) \/
exists u fin,reached Yax s Ycq u /\
evaluate(Ycq,u)=(Some(panSem.Return(ValWord child)),fin) /\Yl t=Yl fin /\
YaR u bs tx msg fence first owns /\YbR u tx ws item /\Yb7 u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(Ykfc input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb
D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)
as[Fail|(post & Ready & Done & Tables & Cached & Pl)].
- now left.
- right.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & fin & Path & Launch & _ & End).
destruct(Yjy _ _ _ _ _ Path _ _ End)as(z & Back & Final);rewrite Done in Back;injection Back as <-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yauc start post C Site)
as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached QG.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yaxq input ctxt s0 k lower en D U P At ltac:(lia))
as(rec & Cur & Bottom & Room).
pose proof(YOm en post(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfW _ _ _ _ _ Path)as(last & Snap & Data).
destruct(YSD post last rec(YN _ _ C _ _ Site)Key Snap)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in Hi;lia. }
pose proof(YZY _ _ _ _ _ Path _ _(reached_root prepared post))as PathU.
pose proof(YbN _ _ _ _ PathU)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+ refine(YGD post u bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
* unfold Yo;now rewrite Gl.
* now rewrite Gl.
* now rewrite Gl.
+ refine(YaTC post u tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
* now rewrite Gl.
* intros;apply Words;lia.
Qed.
End Qaxc.

Module QdGg.
Import Qas.
Import QEH QM5 QaA.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QAY Qbn.
Import QPB.

 
Theorem YivB input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaR st bs tx msg fence first owns ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaF,dispatch))) ->
YaR last bs tx msg fence first owns /\
(forall a,Ykd dispatch msg a ->memory last a=memory st a) /\
(forall a,YX7 start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaR(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaR en bs tx msg fence first owns)by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(YbhU en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:YaR before bs tx msg fence first owns)by(change(YaR(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaN _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YaCL input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaR(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YGr owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+ intros a Obs;apply Chain.
* exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YQu _ _ _ Obs))).
* exact(YcOL input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+ intros a Older;apply Chain.
* left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybp;right;right;right;right;right;auto.
-- unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yasc _ _ _ Older);pose proof(proj1(proj2 Older));lia.
* pose proof Gw as(hp & old & fresh & warm & Hp & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
exact(Yc6G input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
End QdGg.

Module QcLO.
Import Qas.
Import QEH QM5 QaA.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QAY Qbn QA0 Qage.
Import QVo QdGg.

 
Theorem YivW input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
YaR ex bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaR ef bs tx msg fence first owns /\
(forall a,Ykd dispatch msg a ->memory ef a=memory ex a) /\
(forall a,YX7 start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:YaR mark bs tx msg fence first owns)by(change(YaR(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Y8q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykd dispatch msg a \/YX7 start bs a).
assert(Obs:forall a,protected a ->YGr owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YQu _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold Ybp;right;right;right;right;right;auto.
+ unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yasc _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaR result bs tx msg fence first owns /\forall a,protected a ->memory result a=memory after a).
{ destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaR(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaR m bs tx msg fence first owns)by(change(YaR(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Y8q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3 & Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact A).
destruct(YivB input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(YaR(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:YaR lookup bs tx msg fence first owns).
{ apply(YGD result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Ycun lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End & Wc).
pose proof(proj2(YceO lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (YnF lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaR(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YQu _ _ _ O))|].
destruct O as[(_ & Limit)|(High & _)];[apply Old;lia|].
exact(Ybhd input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a
D(Yn _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+ exact(CodeOlder a(Yasc _ _ _ Earlier) (proj1(proj2 Earlier))).
+ apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.

Theorem Yepg input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
YaR ex bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaR ef bs tx msg fence first owns /\forall a,Ykd dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(YivW input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final & Keep & _).
exact(conj Final Keep).
Qed.
End QcLO.

Module Qc6W.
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
Import QbT QlV Qh0 Qas QT QU QPB QVo Qan Qa6 Qai QfU QJ QaW Qcn QaA QcH QaXa QcLM Qcwr QcP Qaa QN Qaq Qar QG Qaz Qbm QcX.
Import QbZc QcLO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Theorem YfQX input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,YnD world item b len ->owns b len) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->
reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yah bs tx ->w2n YF<=w2n bs ->
Yba start world ->YbR ex tx world item ->Yb7 ex world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaR ef bs tx msg fence first owns /\
(forall a,Ykd dispatch msg a ->memory ef a=memory ex a) /\
YbR ef tx world item /\Yb7 ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo & EndTx).
destruct(Yepg input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post & Keep).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(YeJx ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(YdR8 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_ & Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem YiwC input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=Yma world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->
reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yah bs tx ->w2n YF<=w2n bs ->
Yba start world ->YbR ex tx world item ->Yb7 ex world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaR ef bs tx msg fence first owns /\
(forall a,Ykd dispatch msg a ->memory ef a=memory ex a) /\
YbR ef tx world item /\Yb7 ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo & EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A.
destruct(Yxd bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b & len & R & C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(YfQX input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End Qc6W.

Module QdGh.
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
Import alignment.
Import QlV Qh0 Qas QT QU QU9 QaoK QbC Qan Qaj QQ Qa6 Qab Qai QfU Qarl QJ Qcn Qac QbZc QcP Qaa QN Qar QG QAg Qaz QcX.
Import QclE Qc6W.
Open Scope N_scope.
Local Opaque evaluate guestAst.


 
Theorem Yion input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
let builder:=BuilderKeyBuffer buf in
let base:=Yma world item bs pl rows n bo arr tx log builder fence first in
let owns:=Yag base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start world ->YbR warmed tx world item ->Yb7 warmed world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR warmed bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\
YaR post bs tx msg fence first owns /\YbR post tx world item /\Yb7 post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YfQX input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Call)as(End & _ & Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QdGh.

Module QdGi.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlV Qh0 QCy Qas QY QT Qah Qb1 Qkj QU QPB Qm7 Qy7 Qce Q57 Qan QZ Qap Qaj QaI QQ Qa6 Qab Qai Qjn QfU Qaf QJ Qcn Qac QbZc QcP QKy Qaa QN Qaq QiN Qar QG Qaz Qn4 QMt QcX.
Import QclF Qc6W.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.


 
Theorem Yiv7 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,en))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->
Yc8 en child msg ->YfK en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start world ->YbR en tx world item ->Yb7 en world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR en bs tx msg fence first owns ->
Yah bs tx ->w2n YF<=w2n bs ->
Yf0 en(child+n2w 168)%w ->
evaluate(YaF,en)=(Ydq false rv,ended) ->
exists gate z,reached YaF en Ye3 gate /\
evaluate(Ye3,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z /\
Yc8 gate child msg /\YaR gate bs tx msg fence first owns /\
YbR gate tx world item /\Yb7 gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _)
(proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & At & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _).
rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)At Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaR ex bs tx msg fence first owns)
by(change(YaR(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbR ex tx world item)
by(change(YbR(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Yb7 ex world bs)by(change(Yb7(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
destruct(YiwC input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)
as(Ge & Word & Ce & Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split.
- rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+ right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+ left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaR(Yl gate)bs tx msg fence first owns /\
YbR(Yl gate)tx world item /\Yb7(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QdGi.

Module QayD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlV Qh0 QCy Qas QT Qah Qb1 Qkj QawZ Qau QbC Qayj Qan QZ Qap Qaj QaI QQ Qa6 Qab Qai Qjn QfU Q4B Qaf Qarl QJ QaW Qcn Qac Qavg QclE QclF QcLN QcP Qaa QN QiN Qar QG Qmd Qaz QcX.
Import QawT QdGh QdGi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Theorem YiwL input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,en))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->
Yc8 en child msg ->YfK en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start world ->YbR en tx world item ->Yb7 en world bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaR en bs tx msg fence first owns ->
Yah bs tx ->w2n YF<=w2n bs ->
Yf0 en(child+n2w 168)%w ->
evaluate(YaF,en)=(Ydq false rv,ended) ->
YaR ended bs tx msg fence first owns /\YbR ended tx world item /\Yb7 ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(Yiv7 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate & end_ & At & Ret & Exit & Hw & G & C & Pl).
change(YaR(Yl ended)bs tx msg fence first base /\
YbR(Yl ended)tx world item /\Yb7(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab & Ev & _).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaN _ _ _ _ At)as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YG6 gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_ & Next & End)|(arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Next & End)].
- exact(Yce5 start en gate end_ lower child bs tx msg fence first base rv world item
M(Yad _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(YfhV gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Cw & Pw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yion input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gp & Cp & Pp).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yag base key stop).
pose proof(YaGz en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YnU,post)
(YN _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YaTC post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz & Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(Yce5 start en arm end_ lower child bs tx msg fence first base rv world item
M(Yad _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+ change(YaR(Yl arm)bs tx msg fence first base);rewrite E.
exact(YzY z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+ change(YbR(Yl arm)tx world item);now rewrite E.
+ change(Yb7(Yl arm)world bs);now rewrite E.
Qed.
End QayD.

Module Qax8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.

Theorem Yknp input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->
YD s child ->YaR s bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log builder fence first) ->
YjC s child ->Yb7 s ws bs ->
YbR s tx ws item ->
evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached Ycq s(Yh guestFn_frame_start)en /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycq s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last /\
YaR head bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log builder fence first) /\
YbR head tx ws item /\Yb7 head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:YcR s bs pl rows n bo arr tx log builder msg fence first).
{ exact(YzY s bs tx msg fence first owns
(YR bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W)Own). }
destruct(YbtJ input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)
as(en & mid & rv & head & last & out & Entry & Start & Body & Driver & Head & Drive & End & Live).
destruct(YUF input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec & Frame & Cur & Floor & Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ _ D)]. }
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybd en).
{ exact(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en
(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YD en child)by(unfold YD;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjC en child)by(change(YjC(Yl en)child);now rewrite Start).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(YeVg en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(YapM s en tx ws item Start Cache)Body)as(Cached & _ & Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|]]]]].
change(YaR(Yl head)bs tx msg fence first owns /\
YbR(Yl head)tx ws item /\Yb7(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Ge:YaR en bs tx msg fence first owns)
by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yo en hp)by(unfold Yo;rewrite Gl;exact Hp).
split.
- destruct(Yag8 en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys & Keep).
change(YaR mid bs tx msg fence first owns).
apply(YGD en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+ unfold Yo;rewrite Keys by(cbn;tauto);exact He.
+ lia.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros a Limit;apply Keep;destruct Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
* intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Yb7 en ws bs)by(change(Yb7(Yl en)ws bs);now rewrite Start).
pose proof(YapM s en tx ws item Start Cache)as Ce.
refine(proj2(YaTC en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End Qax8.

Module Qcws.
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
Import QlV QcH QjB Qh0 Qf3 Q8w Qas QuV Qcc QaIn QaD Qcy QgK QcbZ QGU Qi0 QcY Qaq Qar Qad Qa4.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

 



Theorem YhbS {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb address:
let s:=YcY head in
YmQ s ->YHx head ->
(forall b len,YV item b len ->w2n b+len<=w2n tx) ->
YbB s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yb7 s ws bs ->YsB bs tx msg item ->
(forall b len,YV item b len ->YS log YH b len) ->
w2n log<=w2n tx ->
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
forall ev rec tail,YaK s ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End(prior & State & Floor)ev rec tail Chain.
assert(Before:forall w q,YaA s w q ->forall b len,YV q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix)_))).
exact(YDR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->);exact Journal|].
split.
+ intros _ w q Live p r I b len Rel.
pose proof(YbNq head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+ exists address,(w2n tx),prior;refine(conj(N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k[(_ & p & r & I & Rel)|(Above & w & it & Live & Seg)]S.
* pose proof(YbNq head b Root Fields ev rec tail Chain p r I b len Rel);lia.
* pose proof(Before w it Live b len Seg);lia.
Qed.

Theorem YllY {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb hp oldTx oldMsg address:
let s:=YcY head in
YmQ s ->YHx head ->
YaA old ws item ->Yo old hp ->w2n hp<=w2n tx ->
YbB s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yb7 s ws bs ->YsB bs oldTx oldMsg item ->
(forall b len,YV item b len ->YS log YH b len) ->
w2n log<=w2n tx ->
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
forall ev rec tail,YaK s ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields(top & H & _ & _ & Low & Ready)Ptr Early Prefix Place Gaps Journal End
Live ev rec tail Chain.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
pose proof Prefix as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & TF & FM & _) & _).
pose proof(Ykyh old hp bs oldTx oldMsg tx msg item Gaps
(proj2(proj2(proj2(proj2 Ready))))Early ltac:(lia))as New.
refine(YhbS head bs pl rows n bo arr tx log buf msg fence first ws item kb address
Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(Ykw old hp ws item Low Ready b len(or_intror Seg))as(_ & _ & Fit);lia.
Qed.
End Qcws.

Module QdGj.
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
Import QlV QcH QjB Qh0 Qas QY QNj Qa6 Qcy QcP Qaq Qar Qaz Qcb QcX.
Open Scope N_scope.

Lemma YltA {F}(head:state 64 F)world item kb bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
let s:=YcY head in
YaR head bs tx msg fence first
(Yma world item bs pl rows n bo arr tx log builder fence first) ->
YbR head tx world item ->Yb7 head world bs ->
sourceBase<=w2n world ->w2n kb+32<=w2n world ->Yah bs tx ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbB s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small(Lo & Hi)Gap.
assert(Post:YaR s bs tx msg fence first(Yma world item bs pl rows n bo arr tx log builder fence first)).
{ exact(Ya6W head s bs pl rows n bo arr tx log builder msg fence first _(fun _ _ W=>or_introl W)Group eq_refl eq_refl eq_refl). }
pose proof Post as(h & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
pose proof Cache as(_ & (_ & Slot) & _ & Room & R).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(YNO s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(Yh4 head s tx h world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold YS;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold YS;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Ytj head tx item b len(YaO _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready & Apart).
exact(conj(YaO _ _ _ Ready)Apart).
Qed.
End QdGj.

Module Qax9.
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
Import Qbx QlV Qh0 Q8w Qas QuV Qcc QaD Qa6 Qcy QgK Qi0 Qcws QdGj QcP QcY Qaq Qar Qaz QcX.
Open Scope N_scope.
Import ListNotations.

Theorem Yhf7 {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:
let s:=YcY head in
YmQ s ->YHx head ->
YaR head bs tx msg fence first
(Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YbR head tx world item ->Yb7 head world bs ->
sourceBase<=w2n world ->Yah bs tx ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YsB bs tx msg item ->
(forall b len,YV item b len ->YS log YH b len) ->
w2n log<=w2n tx ->
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
forall ev rec tail,YaK s ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(YltA head world item(n2w 0)bs pl rows n bo arr tx log buf msg fence first
Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)Order Gap)as Prefix.
refine(YhbS head bs pl rows n bo arr tx log buf msg fence first world item(n2w 0)address
Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(Yc1 head tx item b len(proj2(proj2(proj2(proj2 Cache))))Seg)).
- exact Place.
Qed.
End Qax9.

Module QaxA.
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
Import QlV Qh0 Qr2 Q8w Qas QY Qcc QaE QaD QaQ Qa6 Qcy Qai QeG QJ Qac QgK Qax8 Qi0 Qax9 QcP Qcl QcY QN QaaO Qaq Qar QG QcX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgJM input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->
YD s child ->YaR s bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YjC s child ->Yb7 s ws bs ->
YbR s tx ws item ->
evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->
sourceBase<=w2n ws ->Yah bs tx ->
YsB bs tx msg item ->
(forall b len,YV item b len ->YS log YH b len) ->
exists head last out,reached Ycq s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last /\
YbR head tx ws item /\
forall address,YFl head tx log address ->
YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(Yknp input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache Run)
as(en & mid & rv & head & last & out & Entry & Body & Driver & Drive & End & Group & Cached & Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Before & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(YcIr bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _
Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(Yhf7 head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(YcY head)eq_refl Live)
ev rec tail Chain).
Qed.
End QaxA.

Module QaTm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import words.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QdV QbX Qf8 QgJ Qii Qbx QbT Qcp QbR Qbb QbM Qas Qem Qrc QdU QiI Qm8 Q78 Qbm7 QbCI QqY Qbpb QgC Qpv QasK QeU QY QT Qah QU QdJ Qan Qb5 Qaj QAn QQ Qcs Qbc Qa9 QqA Qab Qai Qbn Qd4 Qaf QJ Qac Qva Qaa QN Qaq Qar QG Qaz QaO Qad Qa4 Qbm QaT Qcb QfN Qae QfW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ya1M {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaV t bs pl rows n bo arr tx log builder /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:Yda(Ybp bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len Part a(Lo & End).
destruct(YmL s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yab5 s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(YoN s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl)_ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(YaF6 s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y0Z _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L & R);apply Words;lia].
-- split;[exact Dom|intros a(L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(Yc8Z s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
apply(Yaqr s t hp top directory parts parts records zones area index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo & End).
destruct(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
Qed.

Theorem Yd5t {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop)area:
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YnB t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(Ydmb s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(Ypk s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(Ydl7 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)
as(Index' & h & dest & index & OldHp & NewHp & Name & Same & Old & New).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YauQ hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(Ya1o hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yaqr s t hp top directory parts more records zones area index
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.

Theorem YhV8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,owns b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YVm s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(Yba7 en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(Yd5t en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yv item)addr(n2w 1)rv(fun _ _=>False)area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final & _).
split.
- change(YaV(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YVm fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.

Lemma Yd8p {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n key)52 ->
YaV t bs pl rows n bo arr tx log builder /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a(L & H).
pose proof(YA7 s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y2C s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(Ydl6 s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YegH s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YbPH s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item & Name & _ & Order & Ready & _).
refine(Yaqr s t hp hp directory parts parts records zones area item
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo & Hi);pose proof(Yc1 s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem Yc0k input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor area:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)s ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YoV input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yaaq s t(YE bs)rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(Yd8p s t bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yd8p s u bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YhV8 u mid bs pl rows n bo arr tx log buf cell directory floor area
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked & Done).
pose proof(YP _ _ _ _ Mark Mu)as Mm.
exact(Yd8p mid t bs pl rows n bo arr tx log buf cell directory floor area
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.

Theorem YgWx input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n YF<=w2n bs ->w2n bs<=floor ->
YnB en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YnB last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,Yea en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YaMO input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(YaTM input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjH en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yea en hp directory parts records zones b len ->
forall a,YA b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(YmL en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(Yae false)=FLOOKUP(globals en)(Yae false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code
(proj2 witness_preserves_index)_ _ Run). }
apply(Yaqr en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo & End).
pose proof(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QaTm.

Module QaVx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Base Classical.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import words alignment.
Import panLang.
Import QbX QaA QCy QbM Qas QY Qkj QU QZ Qaj QNI QaI QaZ QaM QQ Qi9 Qf0 QaQ Qage Qnc QzA Qfc QmN Qbt QEM QtI Qab Qai QaDL Q4B Qaf QJ Qac Qva QaTm QcP Qft Qaa QN QG QdE Qad Qbo Qbl Qae Qsi QzB QZp Qapn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YaXE {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YaR t bs tx msg fence first owns /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YGD s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Ya1M s t hp top bs pl rows n bo arr tx log buf cell directory floor
area M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem YkhJ input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaR s bs tx msg fence first owns ->
YfK s msg bs ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\Yj after frame 112=panSem.Word msg /\
Yg4 after msg te /\Yc8 after frame msg /\YfK after msg bs /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR after bs tx msg fence first owns /\
YnB after bs pl rows n bo arr tx log buf cell directory floor area /\
(Yaj s msg 152 first ->Yaj after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YzY s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YcGO input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(YNe s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(YYP s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Keys;cbn;tauto).
pose proof(YaXE s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yaj s msg 152 first ->Yaj after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem YgGV input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaR s bs tx msg fence first owns ->
YfK s msg bs ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\Yj after frame 112=panSem.Word msg /\
Yg4 after msg te /\Yc8 after frame msg /\YfK after msg bs /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR after bs tx msg fence first owns /\
YnB after bs pl rows n bo arr tx log buf cell directory floor area /\
(Yaj s msg 152 first ->Yaj after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YkhJ input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.

Theorem Yc6H {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg ptr out area:
mapped en ->Ya en(strlit "msg")msg ->Yra en msg ->Yj en msg 24=Word ptr ->
sourceBase<=w2n ptr ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnB en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists entry mid frame hp stop,
reached Ybe en Ycl entry /\evaluate(Ycl,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya entry(strlit "msg")msg /\table_heap_frame en entry hp stop /\
YaV entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(YgP _ _ _ _(proj1 Ytt)_ _ _ _ _(reached_root Ybe en)Run)
as(route & last & Path & Visit & _ & RouteRun).
pose proof(Y7p _ _ _ _ _ Path)as Steps.
change(follows_route YqV Yjo en YdI route)in Steps.
destruct(YPy en route YdI msg ptr Code Msg Reg Cell Steps)as(_ & Arg & Read & _).
destruct(ProofBatch0056.Qapn.YgvU route last _ msg Arg(YN _ _ Code _ _ Visit)
(YblK route last msg ptr _ Arg Read Low RouteRun)RouteRun)
as(entry & mid & packet & frame & _ & At & Body & Frame & Message).
pose proof(Yn _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp & fp & sp & Arena & Ord & Fit).
destruct(YOo en route YdI hp fp sp Code Arena Ord Steps)as(Ptrs & Order & Span & Keep).
set(stop:=Yaa hp(n2w 96))in *.
assert(Hp:Yo en hp)by exact(proj1 Arena).
assert(Top:Yo entry stop)
by(change(Yo(Yl entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(YbN _ _ _ _ Full).
pose proof(QNI.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(Yl entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(YBn key(Reflected key In)en route YdI hp fp sp Code Arena Ord Steps). }
pose proof(Ya1M en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area
M G C Hp Top Align Bound Dom Byte(fun a _ H=>Words a H)Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End QaVx.

Module QaG9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QyV QbM QjN QY Qah QU QbC QhX QNI QaZ QaM QQ Qi9 Qdv Qf0 Qnc Qbt QtI QJ Qac QcP QaR QN Qad Qbo Qbl Qsw Qae Qsi QzB QZp QahH.
Open Scope N_scope.
Lemma YaP6:forall k,List.In k YqZ ->Ybns k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qah.entry_ok k YbH9)(functions guestAst))YqZ=true)
by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate Yi.

Theorem YdLR {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->Yj s msg 24=Word ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached Ybe s YdI route /\evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last /\Ya route(strlit "msg")msg /\Yj route msg 24=Word ptr /\
Ya route(strlit "out")packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
table_heap_frame s route packet stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\
(forall key,List.In key YqZ ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\YZ route bs tx msg fence first(Yag owns packet stop) /\
YlH route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(YgP _ _ _ _(proj1 Ytt)_ _ _ _ _(reached_root Ybe s)Run)
as(route & last & Path & Visit & Slots & E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route YqV Yjo s YdI route)in Steps.
destruct(YPy s route YdI msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YaKp(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as <-.
destruct(Yjy _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(YCf s t(ValWord packet)C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YOo s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=Yaa packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBn key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(YbN _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(YBn key(YaP6 key H)s route YdI packet fp sp C Arena Ordered Steps)|].
exact(YaeV s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QaG9.

Module QaqB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU QaN.
Local Opaque Yi guestAst evaluate.
Import QCy.
Import QaA.
Import QaQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbB QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaI.
Import lemmas.
Import QY Qan.
Import alignment.
Import QmN.
Import Qft Qfc.
Import Qkj Qa6.
Import QhJ.
Import Qcl QeG.
Import extra.
Import option.
Import QcD.
Import QaJ QhL QaF.
Import asm.
Import list.
Import alist.
Import Qwg.
Import QmD Q8I.
Import Q7v.
Import Qaci.
Import QhG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcl QaQ QG Qag.
Import asm.
Import QhL Qak QU.
Import QhG.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QkD QeG Qwg QcB.
Import QhG Qad4 Qak QaJ QaF QhJ.
Import Qaci.
Import QaQ.

Import Qc2.
Import QbB.

Import QaU Qao.
Import QbD.


Import Qcl.
Import Qch.
Import Qf0.

Import QdE.


Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qadh Q8I.
Import QZ.
Import Qbo QaA.
Import Qaz.
Import QaW.
Import QN QT QJ Qaf Qah Qbt QU.
Import QG Qag QQ.
Import Qaa QbH QaZ Qa8 Qad Qae.
Import Qab Qaj Qbb QaO.
Import QdD.
Import Qau QY Qan Qc8.
Import QaN.
Import Qaw.
Import Qb2.
Import Qdm Qdh Qac.
Import Qa9 Qar Qb4.
Import QaT.
Import Qb5 Qbn.
Import QbX.
Import QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx.
Import QgJ Qxw.
Import QMu QQg QRl QA0 Qdy.
Import QmN QLi Q9m Qo8.
Import Q7R Qft Qfc.
Import Qa2.
Import Qas Qi9.
Import QCt.
Import QfD.
Import Qnc.
Import QtI.
Import Qsi.
Import Qcj QaeH.

Import Qrw.
Import Q36.
Import Qaep.
Import ffi.


Import QBs.







Import QaW.
Import Qbt.

Import Qaa QbH QaZ Qad Qae.
Import Qaj Qbb QaO.
Import QdD.
Import Qau QY.

Import Qaw.
Import Qb2.
Import Qac.
Import Qaz.
Import Qa9 Qar Qb4.
Import QaT.
Import Qb5 QjX.
Import QFq.


Import Qc1.
Import QI9 QhW Qbn QbX.
Import QKt QQZ.

Import Qah.
Import Qba QQ.
Import Qab.
Import Qan Qc8.
Import Qdm Qdh Qej.
Import Qir.
Import Qb7 Qas.
Import QanZ QaF7.


Import Qax Qao Qch Qcl QaQ Qeh Qam.
Import QcR QhL Qak.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import Qdw QbO QkR QG.
Import Qk0 QcA Qbw.
Import Qaho QaQt QaW4 QAf QaN.
Open Scope N_scope.

Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaQ QG Qag.
Import asm.
Import QU.
Import QfD Qc2.
Import QbB.
Import Qaf.
Import Parameters.
Import QaU QaZ Qa8 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD.
Import Qdy.
Import Qft.
Import Qcl.
Import extra.
Import option.
Import list.
Import Qch.
Import Qf0.

Import QdE.
Import Qai.
Import QY.
Import QmN.
Import Qfc.
Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qdy Qadh Q8I Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QhK QaA QcP Qsw Qrk Qbt QeK Qde Qi9 QgF QbR QqA Qm8 QaU Qbk QG QJ QQ Qau Qaa Qaj QaN Qai QU Qaw Qae Qac QY QiK Qly Qfy Qas QZ Qab Qa6 QaD Qa8 Qaz Qew QN QT Qaf Qb7 QgA QhW Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qaho Qdy Qf0 QaZ QPm QhK.
Import QJ Qaf.
Open Scope N_scope.
 
Theorem YaYV {F} mark fn body arg sites(start en:state 64 F):
YbDE mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->
exists p s m ls,List.In p sites /\reached QG.entry_call start p s /\Ya s arg m /\Ya en(strlit "msg")m /\
QJ.entry_call s fn[Var Local arg]body ls One /\en=set_locals ls(dec_clock s) /\reached p s body en.
Proof.
intros((D & P) & Header & Off & Initial & Fn & Only & Args)C R.
destruct(Ygb _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YaCu in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc9 _ _ _ _ _ C At Marked)as Member;change(List.In p(YWL fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto || congruence || intuition congruence).
subst xs;pose proof Enter as Whole;destruct Enter as(vs & A & L & Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_ && _)%bool eqn:Ok in L;[pose proof L as L0;injection L as <- <-|discriminate].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye4 v(eq_sym Sh))as(m & ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

 
Theorem YlfF {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycq x ->exists s z,clock x<=clock s /\
reached QG.entry_call start prepared s /\evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w /\reached prepared s Ycq x.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(Ygb _ _ _ D P QG.entry_call start x Ycq Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Edge)as T1;pose proof Edge as Ea.
apply YbUx in Mark;subst p;unfold YaK7 in Edge;inversion Edge;subst.
destruct(Ygb _ _ _ D1 P1 QG.entry_call start z YaK7 Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Step)as T2;pose proof Step as Eb.
apply Ycbe in Mark;subst p.
assert(Mem:Yx z=Yx v /\exists w,Ya z(strlit "snapshot")w).
{ unfold Yaec in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(Ye4 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YN _ _ Code _ _ R)B)end. }
destruct(Ygb _ _ _ D2 P2 QG.entry_call start v Yaec Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Before)as T3;pose proof Before as Ec.
apply YdM8 in Mark;subst p;assert(Route:reached prepared s Ycq x)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_ & w & W);exists w;exact(conj W Route).
Qed.

Theorem Yjpu {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycq x ->
exists p s z,reached QG.entry_call start Yax p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
reached QG.entry_call start prepared s /\evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\
exists w,Ya z(strlit "snapshot")w /\reached prepared s Ycq x.
Proof.
intros C At.
destruct(YlfF start x C At)as(s & z & Tx & Rs & Store & Same & W).
destruct(Ykth start s C Rs)as(x0 & u & en & zz & ret & _ & _ & _ & _ & _ & _ & _ & Ru & Prep).
destruct(Yks YeSF Y8Y start u after_open_site(proj1(proj2 preparation_origins))C Ru ltac:(vm_compute;reflexivity))
as(p & Rp & Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:Y8Y=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.

 
Theorem YggI {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycq x ->
exists p s o ls rt child t msg,reached QG.entry_call start Yax p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
(exists z,evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start YnZ o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt /\
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg /\
exists en site w lw,reached QG.entry_call start Ycl en /\Ya en(strlit "msg")msg /\Yx o=Yx en /\
List.In site[YeY;YtD(strlit "process_message")] /\reached QG.entry_call start site w /\
Ya w(strlit "msg")msg /\en=set_locals lw(dec_clock w) /\reached site w Ycl en /\reached Ycl en Yax p /\reached Yax p Ycq x.
Proof.
intros C At.
destruct(Yjpu start x C At)as(p & s & z & Rp & Prep & Tx & Rs & Store & Same & (snap & W0 & Px0)).
pose proof(ex_intro(fun w=>Ya z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached Yax p Ycq x).
{ eapply Yn;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:Y8Y=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(Yks YctH YnZ start p Y8Y(proj2(proj2 preparation_origins))C Rp ltac:(vm_compute;reflexivity))
as(o & Ro & Edge).
assert(OP:reached YnZ o Yax p)by(rewrite <-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YN _ _ C _ _ Ro)as Co.
unfold YnZ in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt |- _=>destruct(YeuJ o b ls rt Co Ent)as(Eb & msg & Msg)end.
- exfalso;assert(Mk:YctH Y8Y=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One |- _=>destruct(Ye4 v Sh)as(child & ->)end.
match goal with Ev:evaluate(YfI,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt |- _=>
rename Ev into Run;set(t:=u)in *;set(rt0:=rt)in *;set(ls0:=ls)in * end.
destruct(YeWh start o msg C Ro Msg)as(en & Ren & Men & Gen & EO).
destruct(YaYV _ _ _ _ _ start en process_callers C Ren)as(site & w & msg0 & lw & In & Rw & Mw & Me & _ & Gw & WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as <-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(conj(Yn _ _ _ _ _ _ EO OP)PX))))))))).
Qed.

 
Theorem Yaxp input ctxt s0 k lower bo arr pl rows n bs ws site ls msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ydd site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->
let s:=set_locals ls(dec_clock site)in lower<=clock s ->Yk8 bo arr pl rows n bs(fun c=>c=ws)site ->
YagS site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
YaSO bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Cut Inv(Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed & Root & Bad & Only & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q & out & Mark & Out & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & MsgEnd & FirstEnd & Bs & _).
destruct(YoV input ctxt s0 k out _ s D Out Path)as(owner & Owner & Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as <-.
pose proof(YuZ input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_ & _ & Ix & hp0 & d & parts & records & zones & keybuf & fl & _ & _ & _ & _ & _ & KeyEnd & _).
destruct Ix as(hi & journal & kb & items & row & _ & _ & Buf0 & Align & Order & _).
change(FLOOKUP(globals site)Ybz=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as <-.
destruct(YdGE start s lower M(Yad _ _ _ D)U P Here ltac:(exact Cut))
as(h & fp & sp & A & O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite(YN _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite <-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O(ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+ constructor;try assumption;[split;lia].
+ split;[exact Key|split;[exact Journal|split]].
* exact Tables.
* exact(Yzl site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QaqB.

Module Q2E.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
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
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjX Qaz.















Import Qc1.











Import QbD QNJ Qir Qpo Qpr QI8.
Import Qwx.
Import Qxw.
Import QA0 Qdy.
Import QaW QBs Qui.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Q3v Qarp Qat0.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].

Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YqV Yjo=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)YfI=true.
Proof. vm_compute;reflexivity. Qed.

Import QbM Qmr Qva QaVx QcP QzB QZp.
Import Q7u QadP QyV QaG9.
Import QcC Qadd QaJZ Qage.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfI)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfI)[strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
 
Import QaqB Qf0 Qdy QaZ Qa8.
 
Definition Yajd(start x p:state 64 HostMemory.HostMemory)msg:=
exists s z o ls rt child t w lw,
reached QG.entry_call start Yax p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\(exists v,Ya z(strlit "snapshot")v) /\
reached QG.entry_call start YnZ o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt /\
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg /\Ya w(strlit "msg")msg /\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg /\Yx o=Yx(set_locals lw(dec_clock w)) /\
reached YeY w Ycl(set_locals lw(dec_clock w)) /\
reached Ycl(set_locals lw(dec_clock w))Yax p /\reached Yax p Ycq x /\
reached QG.entry_call start YeY w.
Lemma YidW start x p msg:Yajd start x p msg ->
exists w,reached QG.entry_call start YeY w /\Ya w(strlit "msg")msg.
Proof.
intros(s & z & o & ls & rt & child & t & w & lw & H);exists w.
do 11(destruct H as(_ & H));destruct H as(Mw & _ & _ & _ & _ & _ & Rw);exact(conj Rw Mw).
Qed.
Definition Yaoe(start x p:state 64 HostMemory.HostMemory)msg:=
exists s z o ls rt child t w lw sc els,
reached QG.entry_call start Yax p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\(exists v,Ya z(strlit "snapshot")v) /\
reached QG.entry_call start YnZ o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt /\
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg /\Ya w(strlit "msg")msg /\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg /\Yx o=Yx(set_locals lw(dec_clock w)) /\
reached(YtD(strlit "process_message"))w Ycl(set_locals lw(dec_clock w)) /\
reached Ycl(set_locals lw(dec_clock w))Yax p /\reached Yax p Ycq x /\
reached QG.entry_call start Ydd sc /\(exists m,Ya sc(strlit "m")m) /\
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")](Yh guestFn_process_message_call)els One /\
follows_route Y0u Yjo(set_locals els(dec_clock sc))(YtD(strlit "process_message"))w.
Lemma YjU6 start x p msg:Yaoe start x p msg ->
exists sc m,reached QG.entry_call start Ydd sc /\Ya sc(strlit "m")m.
Proof.
intros(s & z & o & ls & rt & child & t & w & lw & sc & els & H);do 17(destruct H as(_ & H));destruct H as(Rsc & (m & Hm) & _).
exists sc,m;exact(conj Rsc Hm).
Qed.
Theorem Yc2d input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ycq x ->
exists p s o child(t:state 64 HostMemory.HostMemory)msg,reached QG.entry_call start Yax p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
(exists z,evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start YnZ o /\Ya o(strlit "msg")msg /\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
(Yajd start x p msg \/Yaoe start x p msg \/
(exists sc,reached QG.entry_call start Yg0 sc /\Ya sc(strlit "m")msg /\clock p<=clock sc /\reached Yg0 sc Yax p /\
forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 sc ->
lower<=clock sc ->lower<=clock t ->
forall bs pl rows n bo arr cell,YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists fence first te tab ak,YaSa p msg bs te tab ak /\w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\
opened_child_layout p child /\Ylw p child /\Yj p child 112=Word msg /\
Yc8 p child msg /\Ybf p child msg /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR p tx world item /\Yb7 p world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
YbB p world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\Yj p msg 24=Yj sc msg 24 /\
(forall dir floor area,YnB sc bs pl rows n bo arr tx log buf cell dir floor area ->
exists packet stop,w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
YaR p bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
YnB p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first /\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,YLk sc tx log address ->YLk p tx log address) /\
(Yau sc ->Yau p))).
Proof.
intros D start U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(proj1 M)as C;pose proof(Yad _ _ _ D)as B.
destruct(YggI start x C At)as(p & s & o & ls & rt & child & t & msg & Rp & Prep & Tx & Snapshot & Ro & Ent & Run & Ep & Msg &
en & site & w & lw_ol & Ren & Men & Gen & In & Rw & Mw & Een_ol & WPen_ol & EP_ol & PX_ol).
assert(Gw:Yx en=Yx w)by(rewrite Een_ol;reflexivity).
pose proof(Yn _ _ _ _ _ _ WPen_ol EP_ol)as WP.
exists p,s,o,child,t,msg;split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exact Snapshot|split;[exact Ro|split;[exact Msg|split;[exact Ep|]]]]]]].
destruct In as[<-|[<-|[]]];[left;destruct Snapshot as(z & Store & Same & Snap);exists s,z,o,ls,rt,child,t,w,lw_ol;rewrite <-Een_ol;
exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol Rw)))))))))))))))))|right].
destruct(Ye9 _ _ _ _ start w ordinary_route_checked C Rw)as(e & Re & Route).
destruct(YaYV _ _ _ _ _ start e route_callers C Re)as(c & sc & m & els_ol & In2 & Rc & Mc & Me & Enter_ol & Ee_ol & CE).
assert(Gc:Yx e=Yx sc)by(rewrite Ee_ol;reflexivity).
destruct In2 as[<-|[<-|[]]];[right|left;destruct Snapshot as(z & Store & Same & Snap);exists s,z,o,ls,rt,child,t,w,lw_ol,sc,els_ol;rewrite <-Ee_ol,<-Een_ol;
exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol(conj Rc(conj(ex_intro _ m Mc)(conj Enter_ol Route))))))))))))))))))))].
assert(Em:m=msg).
{ pose proof(YaKw _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YN _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Me;rewrite Mw,Me in L;injection L as E0;exact(eq_sym E0). }
subst m.
assert(ScP:reached Yg0 sc Yax p)
by exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)WP)).
exists sc;split;[exact Rc|split;[exact Mc|split;[exact(YaH _ _ _ _ ScP)|split;[exact ScP|]]]].
intros sys Rs Rsc Tc Tt bs pl rows n bo arr cell Cat Cache Lo.
pose proof(path_mapped _ _ _ _ M Rs)as Ms0.
destruct(YgFc input ctxt s0 k sys sc lower bs pl rows n bo arr cell D Rs U P Rsc Tc Cat Cache Lo)
as(msg1 & fence & first & Msg1 & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl0 & Gap0 & Gsc & Gaps & PrefixSc & Slot152).
assert(E1:msg1=msg)by(unfold Ya in Msg1,Mc;rewrite Mc in Msg1;injection Msg1 as E0;exact(eq_sym E0)).
subst msg1.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Bs:FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs))
by(pose proof Gsc as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _);exact B0).
change(follows_route(YqV++[seq_first;conditional_no])Yjo e(YtD(strlit "process_message"))w)in Route.
destruct(YQt _ _ _ _ _ _ Route)as(r & mid & Steps1 & Steps2).
pose proof(YN _ _ C _ _ Re)as Ce.
pose proof(f_equal fst Gc:memory e=memory sc)as MemE;pose proof(f_equal snd Gc:globals e=globals sc)as GlE.
destruct(YJC start sc msg lower M B Rc U P Tc Mc)as(ptr & Pl & Region & Cell24).
destruct(Y6O input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(te & Tb & Tg & Mf & C8 & Z152).
destruct(Yada input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(tab & ak & stop & S152 & S160 & WB & WLow & WGap & Old & New).
pose proof(Yage input ctxt s0 k sc msg lower bs D Rc U P Tc Mc Bs)as Inputs.
assert(RegE:Yra e msg)by(exact(Yad4 sc e msg GlE Region)).
assert(CellE:Yj e msg 24=Word ptr)by(unfold Yj;rewrite MemE;exact Cell24).
destruct(YPy e mid r msg ptr Ce Me RegE CellE Steps1)as(Er & Mmid & _ & _);subst r.
pose proof(YaKu _ _ _ Steps2)as Ew;subst w.
destruct Region as(hp & fp & sp & Ptr & Ord & Range).
assert(PtrE:YaL e hp fp sp)by(unfold YaL in *;rewrite GlE;exact Ptr).
destruct(YOo e mid YdI hp fp sp Ce PtrE Ord Steps1)as(PtrsM & OrdM & SpanM & KeepMid).
pose proof New as New0;pose proof Old as Old0.
destruct New as(Hstop & _ & (AkLo & AkHi) & (ks2 & ns2 & ord2 & half2 & _ & _ & EmptyAk & _)).
destruct Old as(ks & ns & ord & half & _ & _ & EmptyAa & _).
assert(Eh:stop=hp)by(unfold Yo in Hstop;rewrite(proj1 Ptr)in Hstop;injection Hstop as E0;exact(eq_sym E0)).
subst stop;change(w2n Yy)with scratchStart in AkHi.
pose proof(path_mapped _ _ _ _ M Rc)as Ms;pose proof(path_mapped _ _ _ _ M Re)as Me';pose proof(path_mapped _ _ _ _ M Rw)as Mm.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Ro)as Mo.
assert(Fsc:YaSa sc msg bs te tab ak)by exact(conj(conj Mf(conj Tg(conj C8 Z152)))(conj S152(conj S160(conj EmptyAa(conj EmptyAk Inputs))))).
pose proof(YcC7 sc e msg bs te tab ak Fsc MemE ltac:(rewrite(proj2 Me'),(proj2 Ms);reflexivity))as Fe.
pose proof(Yd0P e mid msg bs te tab ak hp Fe WLow WGap AkLo ltac:(rewrite(proj2 Mm),(proj2 Me');reflexivity)KeepMid)as Fmid.
pose proof(YcC7 mid en msg bs te tab ak Fmid(f_equal fst Gw)ltac:(rewrite(proj2 Mn),(proj2 Mm);reflexivity))as Fen.
pose proof(YcC7 en o msg bs te tab ak Fen(f_equal fst Gen)ltac:(rewrite(proj2 Mo),(proj2 Mn);reflexivity))as Fo.
assert(U1:YC QG.entry_call start(lower+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
destruct(YctL input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg te Msg(proj1 Fo))as(L112 & EmT & KeepT).
assert(Mt:mapped t)by exact(YP _ _ _ _ Run Mo).
pose proof(Yd0P o t msg bs te tab ak hp Fo WLow WGap AkLo ltac:(rewrite(proj2 Mt),(proj2 Mo);reflexivity)ltac:(intros a Ha;apply KeepT;lia))as Ft.
assert(Fr2:table_heap_frame sc e hp hp).
{ constructor;[exact(proj1 Ptr)|unfold Yo;rewrite GlE;exact(proj1 Ptr)|exact(YaeF start sc hp M B Rc(proj1 Ptr))|change(w2n Yy)with scratchStart;lia|
now rewrite GlE|now rewrite GlE|now rewrite(proj2 Me'),(proj2 Ms)|rewrite(YFv _ _ _ _ Re),(YFv _ _ _ _ Rc);reflexivity|intros a _;now rewrite MemE]. }
set(stop2:=Yaa hp(n2w 96))in *.
assert(Fr3:table_heap_frame e mid hp stop2).
{ constructor;[exact(proj1 PtrE)|exact(proj1 PtrsM)|destruct OrdM as(_ & _ & _ & _ & _ & Aln & _);exact Aln|change(w2n hp<=w2n stop2<=scratchStart);destruct OrdM as(_ & HiStop & _);lia|
exact(YGQ _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)|exact(YGQ _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)|
now rewrite(proj2 Mm),(proj2 Me')|rewrite(YFv _ _ _ _ Rw),(YFv _ _ _ _ Re);reflexivity|exact KeepMid]. }
pose proof Fr3 as[_ HmidP AlM SpM _ _ _ _ _].
assert(GlO:globals o=globals mid)by exact(eq_trans(f_equal snd Gen:globals o=globals en)(f_equal snd Gw:globals en=globals mid)).
assert(MemO:memory o=memory mid)by exact(eq_trans(f_equal fst Gen:memory o=memory en)(f_equal fst Gw:memory en=memory mid)).
assert(Fr4:table_heap_frame mid o stop2 stop2).
{ constructor;[exact HmidP|unfold Yo;rewrite GlO;exact HmidP|exact AlM|lia|now rewrite GlO|now rewrite GlO|now rewrite(proj2 Mo),(proj2 Mm)|
rewrite(YFv _ _ _ _ Ro),(YFv _ _ _ _ Rw);reflexivity|intros a _;now rewrite MemO]. }
assert(KeysT:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply andb_true_iff in Checks as[_ Open].
exact(YbD key _(Ybw key 10)YfI Open(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
assert(Fr5:table_heap_frame o t stop2 stop2).
{ constructor;[unfold Yo;rewrite GlO;exact HmidP|unfold Yo;rewrite KeysT by(cbn;tauto);rewrite GlO;exact HmidP|exact AlM|lia|
apply KeysT;cbn;tauto|apply KeysT;cbn;tauto|now rewrite(proj2 Mt),(proj2 Mo)|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|
intros a Ha;apply KeepT;pose proof SpM as(_ & HL);change(w2n Yy)with scratchStart in HL;lia]. }
pose proof(YBJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gsc Fr2)as Ge.
pose proof(YBJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ge Fr3)as Gm.
pose proof(YBJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gm Fr4)as Go.
pose proof(YBJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Go Fr5)as Gt.
assert(Ws2:FLOOKUP(globals e)(strlit "ws")=FLOOKUP(globals sc)(strlit "ws"))by now rewrite GlE.
assert(Ws3:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))
by exact(YGQ _ _ _ _ _ _ _ Ce wrapper_path_keeps_ws Steps1).
assert(Ws4:FLOOKUP(globals o)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws"))by now rewrite GlO.
assert(Ws5:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals o)(strlit "ws")).
{ exact(YbD(strlit "ws")_(Ybw(strlit "ws")10)YfI open_keeps_ws(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
pose proof Gsc as(hp1 & old1 & fresh1 & warm1 & HpS & _ & _ & BT & TF & FM & MF & FH & _).
assert(hp1=hp)by(unfold Yo in HpS;rewrite(proj1 Ptr)in HpS;injection HpS as E0;exact(eq_sym E0)).
subst hp1.
assert(Tx1:w2n tx<=w2n hp)by lia.
assert(Tx2:w2n tx<=w2n stop2)by lia.
assert(TxB:w2n bs<=w2n tx)by lia.
destruct(placed_cache_frame sc e hp hp tx bs world item Fr2 Tx1 Ws2 Cached Pl0 TxB)as(C2 & Pl2).
destruct(placed_cache_frame e mid hp stop2 tx bs world item Fr3 Tx1 Ws3 C2 Pl2 TxB)as(C3 & Pl3).
destruct(placed_cache_frame mid o stop2 stop2 tx bs world item Fr4 Tx2 Ws4 C3 Pl3 TxB)as(C4 & Pl4).
destruct(placed_cache_frame o t stop2 stop2 tx bs world item Fr5 Tx2 Ws5 C4 Pl4 TxB)as(C5 & Pl5).
subst p.
assert(Fp:YaSa(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg bs te tab ak)by exact Ft.
destruct(Y1z input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt)as(Pk & Lay).
assert(Bd:forall i,i=152 \/i=160 ->w2n(Y8(memory o)msg i)+32<=scratchStart).
{ pose proof Fo as(_ & (_ & G152) & (_ & G160) & _);unfold Yj in G152,G160.
intros i[->| ->];unfold Y8;[rewrite G152|rewrite G160];cbn[theWord];lia. }
pose proof Fo as(_ & (_ & G152) & _).
destruct(YaXr input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg tab Mf Msg G152 Bd)as(Hw & L176 & _ & _).
assert(LinksP:Ybf(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))child msg).
{ split;[|exact L176].
destruct Hw as(tb & _ & H168 & H152);unfold Y8;unfold Yj in H168,H152;change(memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t)))with(memory t);rewrite H168,H152;reflexivity. }
exists fence,first,te,tab,ak;split;[exact Fp|split;[exact WLow|split;[exact WGap|]]].
split;[exact Lay|split;[exact Pk|split;[exact L112|split;[exact Hw|split;[exact LinksP|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|split;[exact OriginCache|split;[exact C5|split;[exact Pl5|split;[exact Gap0|split;[exact Gt|split;[exact Gaps|]]]]]]].
assert(KeepAll:forall a,w2n a+8<=w2n hp ->memory t a=memory sc a).
{ intros a Fa;assert(Fb:w2n a+8<=w2n stop2)by lia.
exact(eq_trans(table_older_words _ _ _ _ Fr5 a Fb)(eq_trans(table_older_words _ _ _ _ Fr4 a Fb)(eq_trans(table_older_words _ _ _ _ Fr3 a Fa)(table_older_words _ _ _ _ Fr2 a Fa)))). }
split;[|split;[intros a Fit;apply KeepAll;lia|split;[
unfold Yj;apply KeepAll;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|]]].
{ intros kb Low.
pose proof(Ybiw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(PrefixSc kb Low)Fr2 Ws2)as K2.
pose proof(Ybiw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Fr3 Ws3)as K3.
pose proof(Ybiw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 Fr4 Ws4)as K4.
pose proof(Ybiw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 Fr5 Ws5)as K5.
exact(Yxj world item kb bs pl rows n bo arr tx log builder msg fence first t
(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)K5). }
split;[|split;[destruct S152 as(_ & S152);destruct Slot152 as(_ & S1);rewrite S152 in S1;injection S1 as E0;exact E0|
split;[pose proof Gsc as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0 & _);exact T0|split]]].
2:{ intros address Old1.
refine(YbYm sc t bs pl rows n bo arr tx log builder hp address
(YnF sc bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gsc)
(proj1 Ptr)ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity)KeepAll _ Old1).
intros key I;assert(Ks:List.In key YqZ)by(cbn in I|-*;tauto).
pose proof open_keeps_journal as Checks;rewrite List.forallb_forall in Checks.
rewrite(YbD key _(Ybw key 10)YfI(Checks key I)(set_locals ls(dec_clock o))t _(proj1 Mo)Run).
change(FLOOKUP(globals o)key=FLOOKUP(globals sc)key);rewrite GlO,<-GlE.
exact(YBn key(YaP6 key Ks)e mid YdI hp fp sp Ce PtrE Ord Steps1). }
2:{ intros Older.
pose proof Fr5 as[_ HpT _ _ _ _ _ _ _].
assert(ByteT:be t=be sc).
{ transitivity(be o);[exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
rewrite(YFv _ _ _ _ Ro),(YFv _ _ _ _ Rc);reflexivity. }
apply(YGe t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))eq_refl eq_refl eq_refl).
refine(Y3V sc t bs pl rows n bo arr tx log builder
(YnF sc bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gsc)
(YnF t bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gt)
hp stop2(proj1 Ptr)HpT ltac:(lia)ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity)ByteT _ Older).
intros h a H0 _ Fit;unfold Yo in H0;rewrite(proj1 Ptr)in H0;injection H0 as <-;exact(KeepAll a Fit). }
intros dir floor area Scan;exists hp,stop2;split;[lia|split;[exact SpanM|]].
set(regions:=YR bs pl rows n bo arr tx log builder fence first)in *.
assert(Catalog_keys:forall key,List.In key[strlit "bal_accounts";Yae false] ->
FLOOKUP(globals mid)key=FLOOKUP(globals e)key /\FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;split.
- pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBn key(Reflected key ltac:(cbn in I|-*;tauto))e mid YdI hp fp sp Ce PtrE Ord Steps1).
- pose proof open_keeps_catalog as Checks;rewrite List.forallb_forall in Checks.
exact(YbD key _(Ybw key 10)YfI(Checks key I)(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
pose proof(Catalog_keys _(or_introl eq_refl))as(Am & At');pose proof(Catalog_keys _(or_intror(or_introl eq_refl)))as(Im & It).
destruct(YaXE sc e hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions
(fun _ _ O=>O)Ms Gsc Scan Fr2 ltac:(now rewrite GlE)ltac:(now rewrite GlE))as(We & Se).
pose proof(YaKa e mid bs tx msg fence first hp stop2 regions We(proj1 PtrE)HmidP AlM ltac:(lia)
(YGQ _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)(YGQ _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)
ltac:(now rewrite(proj2 Mm),(proj2 Me'))ltac:(rewrite(YFv _ _ _ _ Rw),(YFv _ _ _ _ Re);reflexivity)KeepMid)as Wm.
destruct(YaXE e mid hp stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions
(fun _ _ O=>O)Me' We Se Fr3 Am Im)as(_ & Sm).
set(owns:=Yag regions hp stop2)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len O;now left).
destruct(YaXE mid o stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mm Wm Sm Fr4 ltac:(now rewrite GlO)ltac:(now rewrite GlO))as(Wo & So).
destruct(YaXE o t stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mo Wo So Fr5 At' It)as(Wt & St).
split;[exact Wt|].
exact(YVm t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
bs pl rows n bo arr tx log buf cell dir floor area eq_refl St).
Qed.

Theorem Ykds input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ycq x ->
exists p s o child(t:state 64 HostMemory.HostMemory)msg,reached QG.entry_call start Yax p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
(exists z,evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start YnZ o /\Ya o(strlit "msg")msg /\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
((exists w,reached QG.entry_call start YeY w /\Ya w(strlit "msg")msg) \/
(exists sc m,reached QG.entry_call start Ydd sc /\Ya sc(strlit "m")m) \/
(exists sc,reached QG.entry_call start Yg0 sc /\Ya sc(strlit "m")msg /\clock p<=clock sc /\reached Yg0 sc Yax p /\
forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 sc ->
lower<=clock sc ->lower<=clock t ->
forall bs pl rows n bo arr cell,YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists fence first te tab ak,YaSa p msg bs te tab ak /\w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\
opened_child_layout p child /\Ylw p child /\Yj p child 112=Word msg /\
Yc8 p child msg /\Ybf p child msg /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR p tx world item /\Yb7 p world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
YbB p world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\Yj p msg 24=Yj sc msg 24 /\
(forall dir floor area,YnB sc bs pl rows n bo arr tx log buf cell dir floor area ->
exists packet stop,w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
YaR p bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
YnB p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first /\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,YLk sc tx log address ->YLk p tx log address) /\
(Yau sc ->Yau p))).
Proof.
intros D start U P At.
destruct(Yc2d input ctxt s0 k x lower D U P At)as(p & s & o & child & t & msg & Rp & Prep & Tx & Snapshot & Ro & Msg & Ep & Cases).
exists p,s,o,child,t,msg;do 7(split;[assumption|]).
destruct Cases as[Cre|[Ord|Sys]];[left;exact(YidW _ _ _ _ Cre)|right;left;exact(YjU6 _ _ _ _ Ord)|right;right;exact Sys].
Qed.
End Q2E.

Module Qazs.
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
Import alignment.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import words.
Import Qau Qaj Qab Q98 QawT QiN.
Import QaA QlV QjB Qh0 Qci QCy Qas QjN QY QT Qkj Qan Qbg QFx QaM QaQ QAf Qa6 QVs Qfc QmN Qai Qaf QJ Qcn Qac QcP Qcl Qft Qaa QN Qar QG Qaz Qad Qbl Qae QcX.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QzA Qavg QZ QhG QQ QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem YkeV input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
evaluate(Ytn,z)=(None,x) ->Yx z=Yx post ->Ya z(strlit "snapshot")snap ->
reached QG.entry_call start Ycq x ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=Yma ws item bs pl rows n bo arr tx log builder fence first in
YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yba start ws ->YbR s tx ws item ->Yb7 s ws bs ->
(forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YaR x bs tx msg fence first owns /\YbR x tx ws item /\Yb7 x ws bs.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached Yax s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YC QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
 
assert(Ready:YaR post bs tx msg fence first owns /\YbR post tx ws item /\Yb7 post ws bs).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yx post=Yx finish ->
YaR finish bs tx msg fence first owns ->YbR finish tx ws item ->Yb7 finish ws bs ->
YaR post bs tx msg fence first owns /\YbR post tx ws item /\Yb7 post ws bs).
{ intros finish Domain Byte Eq G C Pl.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
split;[exact(Ya6W finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h & _ & _ & _ & _ & _ & _ & BT & _).
refine(YaTC finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(YaQ YI preparation s)as(work & W).
destruct(YCh s post work(proj1 Ms)Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data(YcX3 s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)Cache Place).
- pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Yca depth child 112 Md Record);[lia|reflexivity]).
destruct(YO5 false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(Yn _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(Yn _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(Yn _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(Q3v.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Cdis & Pd).
pose proof(Ybiw s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(YBJ s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YcX3 dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
assert(Args:YfK dispatch msg bs)by(unfold YfK,Yj in *;now rewrite Dt).
assert(Handle:Yc8 dispatch child msg)by(unfold Yc8,Yj in *;now rewrite G,Dt).
assert(Slot:Yaj dispatch child 112 msg)
by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Mc);apply(Yca dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:Yf0 dispatch(child+n2w 168)%w).
{ apply(Yue start s depth dispatch lower child _ M
(Yad _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaF,dispatch)))).
{ pose proof(YaN _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
destruct(YiwL input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Done Cells Record Slot Handle Args Bs Work Cdis Pd Away Own Order Floor Ord Eval)as(Ge & Ce & Qe).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _ Ge Ce Qe).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal Yx End:Yx(Yl finish)=Yx(Yl ended)). }
 
destruct Ready as(Tables & Cached & Pl).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yaxq input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec & Cur & Bottom & Room).
pose proof(YOm s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbE _ _ _ _ _ _ Ea Ew Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in Hi;lia. }
split.
- refine(YGD post x bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
+ unfold Yo;now rewrite Gl.
+ now rewrite Gl.
+ now rewrite Gl.
- refine(YaTC post x tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
+ now rewrite Gl.
+ intros;apply Words;lia.
Qed.
End Qazs.

Module QVx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QlV Qh0 Qr2 Q8w Qas QY Qcc QaE QaD QaQ Qa6 Qcy Qai QeG QJ Qac QgK Qi0 Qax9 QcP QcY QN QaaO Qaq Qar QG QcX.
Import Qam Qbs QQ QhG Qcl Qe4 Qax8 QaxA.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YatS {F}(s y:state 64 F):code s=Yi ->evaluate(start_call,s)=(None,y) ->
exists en mid rv,child_run start_call s(Yh guestFn_frame_start)en /\Yl en=Yl s /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\Yl y=Yl mid.
Proof.
intros C Run.
destruct(YcW s y None _ _ Run)as(body & ls & rt & v & mid & Ent & Body & Eq & _).
pose proof Ent as(vs & _ & L & _).
assert(Fn:exists ps,FLOOKUP Yi(strlit "frame_start")=Some(ps,(Yh guestFn_frame_start,One)))
by(eexists;vm_compute;reflexivity).
destruct Fn as(ps & Fn).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as E;subst body.
exists(set_locals ls(dec_clock s)),mid,v;split;[exact(called_run _ _ _ _ _ _ _ Ent)|split;[reflexivity|exact(conj Body Eq)]].
Qed.
 
Theorem Yknh input ctxt s0 k lower s y head child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->
YD s child ->YaR s bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log builder fence first) ->
YjC s child ->Yb7 s ws bs ->
YbR s tx ws item ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
YaR head bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log builder fence first) /\
YbR head tx ws item /\Yb7 head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head.
set(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map0 Site)as Mx.
destruct(YatS s y(proj1 Mx)StartRun)as(en & mid & rv & Edge & Start & Body & Back).
assert(Entry:reached Ycq s(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
rewrite Back in Head.
destruct(YUF input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec & Frame & Cur & Floor & Gap).
pose proof Map0 as Map.
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybd en).
{ exact(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en
(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YD en child)by(unfold YD;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjC en child)by(change(YjC(Yl en)child);now rewrite Start).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(YeVg en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(YapM s en tx ws item Start Cache)Body)as(Cached & _ & Words).
change(YaR(Yl head)bs tx msg fence first owns /\
YbR(Yl head)tx ws item /\Yb7(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Ge:YaR en bs tx msg fence first owns)
by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yo en hp)by(unfold Yo;rewrite Gl;exact Hp).
split.
- destruct(Yag8 en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys & Keep).
change(YaR mid bs tx msg fence first owns).
apply(YGD en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+ unfold Yo;rewrite Keys by(cbn;tauto);exact He.
+ lia.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros a Limit;apply Keep;destruct Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
* intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Yb7 en ws bs)by(change(Yb7(Yl en)ws bs);now rewrite Start).
pose proof(YapM s en tx ws item Start Cache)as Ce.
refine(proj2(YaTC en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.

Theorem Ykni input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->
YD s child ->YaR s bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YjC s child ->Yb7 s ws bs ->
YbR s tx ws item ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
sourceBase<=w2n ws ->Yah bs tx ->
YsB bs tx msg item ->
(forall b len,YV item b len ->YS log YH b len) ->
YaR head bs tx msg fence first(Yma ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\
YbR head tx ws item /\Yb7 head ws bs /\
forall address,YFl head tx log address ->
YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head Base Order Gaps Journal.
destruct(Yknh input ctxt s0 k lower s y head child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache StartRun Head)as(Group & Cached & Pl).
split;[exact Group|split;[exact Cached|split;[exact Pl|]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Before & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(YcIr bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _
Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(Yhf7 head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(YcY head)eq_refl Live)
ev rec tail Chain).
Qed.
End QVx.

Module QNe.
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
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YaTq input ctxt s0 k b sys lower bs arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YdZ start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D(Yn _ _ _ _ _ _ At Site)Time U P)
as(b0 & hp & world & base & bo & item & At0 & _ & H & _ & Name & Early & Work & Cache & _ & _ & Place & _).
pose proof(YfZ start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as <-.
rewrite B in Name;injection Name as <-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.

Lemma YcKh {F}(s:state 64 F)bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:
YbO s bo arr pl rows n bs c ->YbO s bo0 arr0 pl0 rows0 n0 bs0 c0 ->
bs=bs0 /\arr=arr0.
Proof.
intros((B & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (O & _ & _ & Fields) & _) & _)
((B0 & _) & (idx0 & h0 & key0 & log0 & hdr0 & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (O0 & _ & _ & Fields0) & _) & _).
rewrite B in B0;injection B0 as <-;rewrite O in O0;injection O0 as <-.
destruct(Fields 56 arr(or_introl eq_refl))as(_ & _ & A).
destruct(Fields0 56 arr0(or_introl eq_refl))as(_ & _ & A0).
rewrite A in A0;injection A0 as <-;auto.
Qed.
End QNe.

Module QbAq.
Import QaN QbH Qdm QQg QalC Qbz QaWI.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Import QQZ QKt QMv.
Theorem YeSB input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys Yg0 sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj sc msg 24=Word target /\memory sc target=memory sys target.
Proof.
intros D start Out Site U P W Time Name S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydcb sys sc(proj1 Ms)W)
as(mid & ls & rt & ev & post & Fresh & Ent & Call & Mid & Next & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in *.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(YaBg start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Catalog).
rename keybuf into buf.
pose proof(YaBh start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(YcPW mid ls rt(proj1 Mm)Ent)as(target & Target & Addr).
set(ent:=set_locals ls(dec_clock mid))in *.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & OwnB & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_ & _ & _ & h & dir & parts0 & records0 & zones0 & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(Ya4w start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
assert(Observed:
(YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YbLj bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables & _)WTime Witness Seen.
pose proof Tables as(probeHp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(Ybaf input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done & SeenPost).

pose proof(proj1 Done)as(hp1 & os & fs & Ptr & _ & Hi & BsFit & TxFit & _).
assert(ReadyPtr:Yo ready hp1)by exact Ptr.
destruct(Y05 sys ready sc hp1 Ms Mr ReadyPtr Hi Next Route)as(m & Nm & LowMsg & _ & Keep).
pose proof(Yn _ _ _ _ _ _ At W)as Full.
destruct(YasZ _ _ _ _ body start sys sc system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent & Self & Path).
pose proof(YaED sys parent(proj1 Ms)Self)as <-.
assert(TargetSc:Ya sc(strlit "target")target).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(Ybad start sc msg target lower M Base Full U P Time Name TargetSc)as AddressSlot.

exists target;split;[exact Origin|split;[exact Lo|split;[exact Near|split;[exact AddressSlot|]]]].
rewrite Keep by lia;exact SeenPost.
Qed.
End QbAq.

Module QcLP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qb1 Qwd QsJ QaNT Qa20 QQ QaQ QdH Qfc QmN Qab QaH Qbq QfU QJ Qag Qaa QN Qay.
Import Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ykex {F}(s t:state 64 F)child msg te tx:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall depth dispatch ended v,reached preparation s YaX depth ->
Yx depth=Yx s ->reached YaX depth YaF dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaF,dispatch)=(Some(panSem.Return v),ended) ->YIW dispatch ended tx) ->
YIW s t tx /\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec & Ev & _)Link(Size & _ & Env & Zero)Run Keep.
destruct(YaQ YI preparation s)as(k & Work).
destruct(YCh s t k(proj1 M)Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;split;[exact(Yfgj s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(YO5 false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en & last & v & Site & Init & Call & End).
assert(Data:Yx en=Yx s)
by(unfold Yx;rewrite(f_equal(@memory _ _)Init:memory en=memory depth),
(f_equal(@globals _ _)Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold Yx;now rewrite Mem,Gl)Site Init Call).
intros a A;rewrite Back,(f_equal(@memory _ _)End:memory finish=memory last),Keep.
+ now rewrite(f_equal fst Data:memory en=memory s).
+ unfold QaNT.journal_header,Yj;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yaq1 depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End QcLP.

Module Qccl.
Import QaN QbH Qdm QQg QalC Qbz QaWI.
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


Import Qn0 QAp Qaby QI8 Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qcp.


Import Qah QchD Qu7 QdR QeH Qbk Qfj.
Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QT Qaf Qaj QaB Qai QU Qaz Qad Qau Qan Qsw QaI QalC Qdm Qbz QaWI.
Import Qrk.
Import Qabs QchE QaD QcD QaT QaO QZ Qaq.
Import QY Qb1 Qwd QsJ QaNT Qa20 QQ QaQ QdH Qfc QmN Qab QaH Qbq QfU QJ Qag Qaa QN Qay.
Import Qac.
Import QbXl Qcq QchB Qb9p QbSv QdD QaE1 Q7u QbAq Qajb QcLP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Import QQZ QKt QMv.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma Ykey {F}(s t:state 64 F)child msg te:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
evaluate(preparation,s)=(None,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec & Ev & _)Link(Size & _ & Env & Zero)Run.
destruct(YaQ YI preparation s)as(k & Work).
destruct(YCh s t k(proj1 M)Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;now rewrite Gl. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yaq1 depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.

 
Theorem YkdY input ctxt s0 k out sys sc lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys Yg0 sc ->lower<=clock sc ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log address,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\YLk sc tx log address.
Proof.
intros D start Out Site U P W Time S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydcb sys sc(proj1 Ms)W)
as(mid & ls & rt & ev & post & Fresh & Ent & Call & Mid & Next & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in *.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(YaBg start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Catalog).
rename keybuf into buf.
pose proof(YaBh start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(YcPW mid ls rt(proj1 Mm)Ent)as(target & Target & Addr).
set(ent:=set_locals ls(dec_clock mid))in *.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & OwnB & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_ & _ & _ & h & dir & parts0 & records0 & zones0 & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(Ya4w start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
assert(Observed:
(YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YbLj bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables & _)WTime Witness Seen.
pose proof Tables as(probeHp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(Ybaf input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done & SeenPost).

assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(Yduy ent post _(proj1 Mm)Call).
exact(YcRp sys mid(YN _ _(proj1 M)_ _ At)Fresh). }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(YMe start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(YdAY start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
assert(Cap:FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbC))).
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbC))).
rewrite(Ybrn ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
assert(Jr:FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(Ybrn ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto));exact Jmid. }
pose proof(YduK bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(YbNz mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime)as Headers.
destruct(YGX bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(TablesR & _).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof TablesR as(hr & oldr & freshr & Ptr & A & Hi & BsFit & TxFit & _).
destruct(Y05 sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg & Name & LowMsg & _ & Keep).
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbN _ _ _ _ From).
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(TsSc:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx)).
{ pose proof system_constructor_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite(YGQ _ _ _ _ _ _ _(proj1 Mr)(Reflected(strlit "ts")ltac:(cbn;tauto))Route).
pose proof TablesR as(? & ? & ? & _ & _ & _ & _ & _ & _ & T0 & _);exact T0. }
assert(R0:exists address,YLk ready tx log address).
{ destruct(Headers 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj Zero(conj Jr(conj Cap(conj Slot(conj Count _))))))).
intros off[<-|[<-|[<-|[<-|[]]]]].
- destruct(Headers 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
- destruct(Headers 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
- destruct(Headers 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
- destruct(Headers 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
destruct R0 as(address & R0);exists tx,log,address;split;[exact JournalName|split;[exact TsSc|]].
exact(YbYm ready sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hr address TablesR Ptr Dom Keep Js R0).
Qed.
End Qccl.

Module Qa1l.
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
Import QdV QbX QrB Qii QbT QaB Qcp QbR Qbb Qas Qm8 QbCL QC5 QbJs QY QT QU Qau Qan Qb5 Qaj Qa0 QaI QQ QsQ Qab Qai Qbn QbN Qip QBj QJ QaW Qac Qe4 Qgh Qaa QN Qaq QoD Qar QG Qaz QaO Qbm QaT Qav Qsw QBv Qnn Qx8.
Import Qva QaTm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi5E {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaC else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaC]else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yaj s base(record_offset row)(Yv r)).
{ destruct block;cbn[base specs]in *.
- destruct(Ybg s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(Ybg s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(YC5 kind)=Some(ValWord(Yv r))).
{ destruct block;cbn[kind base row]in *.
- exact(YAZ s "bs" bs 72(Yv r)Bs Slot).
- exact(YAZ s "ts" tx 8(Yv r)Ts Slot). }
change(evaluate(YC3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(YVm s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yv r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,owns b len /\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yxd bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yv r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yba7 en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|split].
- apply(YVm last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(Yd5t en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v(fun _ _=>False)area
Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition Yars {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YnB s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma YbfE {F}(s t:state 64 F):Yl t=Yl s ->Yars s ->Yars t.
Proof.
intros Frame(Group & Catalog);split.
- change(YaV(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(YVm s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame := YbfE.

Theorem Yi4i {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->Yars s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Yars en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yars last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Yars t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->Yars x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->Yars y /\observe y).
{ intros x y block Map(Tables & Catalog)SeenX Addr Mark.
destruct(Yi5E x y bs pl rows count bo arr tx log buf cell directory floor area block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybp;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaB(Y44 true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(Yjk _ _ _ _ Returned))as Before.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem YjXR input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
Yars s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->Yars en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yars t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yi4i s t addr rv observe Preserve
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group & Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yazp input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- exact(YgWx input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area
nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YjXQ input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
Yars s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->Yars en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yars t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site,Witness.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YjXR
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out YfY b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yad _ _ _ D)as Base.
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top & Fr & Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(Ya1M b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B)Hp Stop Al Span Domain Byte(fun a _ H=>Keep a H)Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.

Local Abbreviation Yrq := (Yh guestFn_get_code).
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem Ycue input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
Yars s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->Yars en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yars t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YjXQ
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid & SeenMid).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(Yn _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(Yc0k input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out Full(proj1 Before)(proj2 Before)CodeRun)as Done.
pose proof(proj2(YdJA bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full
(conj(proj1 Before)(YhpU _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ActiveAccountLookup.
End Qa1l.

Module Qb4J.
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
Import Qn0 QAp Qaby QI8 Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qcp.

Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Import Qabs Qlq Qa1l.
Import Qva QaTm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Theorem Yi4j input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
YhR sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys YkT ready /\
evaluate(YkT,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
lower<=clock ready /\w2n YF<=w2n bs /\Yah bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YczB start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(YxX,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxX mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target & Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRh true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(YbfQ start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P ltac:(lia)Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(Ya4w start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(Ycue bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit BufFit ltac:(lia)KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YbfE bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Before))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables & _)WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(Ybaf input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done & SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YF<=w2n bs)by lia.
assert(Order:Yah bs tx)by(unfold Yah;lia).
destruct(YbfE bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.

Theorem Yezi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
YhR sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
lower<=clock wrapper /\Ya wrapper(strlit "m")msg /\
w2n YF<=w2n bs /\Yah bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YnB wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
Yaj wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yi4j input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & JournalName & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(YafW YFr YkT Yg0 ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(Yada input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbN _ _ _ _ From).
pose proof(QNI.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(Ya1M ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(plan tx)Mr Group Catalog Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup & WCatalog).
pose proof(YaHT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YasZ _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent & Self & Path).
pose proof(YaED sys parent(proj1 Ms)Self)as <-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(Ybad start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qb4J.

Module QclG.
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




Import Qabs Qlq Qa1l.
Import Qva QaTm.
Import QaN.
Import Qn0 QAp Qaby QI8 Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qcp.

Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Import QQZ QKt QMv.
Import QbAq Qb4J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

 
Theorem YgFk input ctxt s0 k out sys sc lower bs pl rows n bo arr cell plan:
YhR sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys Yg0 sc ->lower<=clock sc ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n YF<=w2n bs /\Yah bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
w2n(YE bs)+64<=w2n arr+128 /\
YaV sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB sc bs pl rows n bo arr tx log buf cell directory floor(plan tx).
Proof.
intros SeedArea D start Out Site U P W Time S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydcb sys sc(proj1 Ms)W)
as(mid & ls & rt & ev & post & Fresh & Ent & Call & Mid & Next & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in *.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(YaBg start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Catalog).
rename keybuf into buf.
pose proof(YaBh start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(YcPW mid ls rt(proj1 Mm)Ent)as(target & Target & Addr).
set(ent:=set_locals ls(dec_clock mid))in *.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & OwnB & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_ & _ & _ & h & dir & parts0 & records0 & zones0 & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(Ya4w start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
pose proof(YbfQ start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P Before Fresh S Group Catalog)as Early.
assert(Observed:
(YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(Ycue bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit KeyFit ltac:(lia)KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YbfE bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Early))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables & _)WTime Witness Seen.
pose proof Tables as(probeHp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(Ybaf input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done & _).
destruct(YbfE bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(TablesR & Final).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof TablesR as(hr & oldr & freshr & Ptr & A & Hi & BsFit & TxFit & _).
destruct(Y05 sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start sc next M Base Full Hn)as Aln.
destruct(Yada input ctxt s0 k sc msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbN _ _ _ _ From).
pose proof(QNI.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(Ya1M ready sc hr next bs pl rows n bo arr tx log buf cell directory floor
(plan tx)Mr TablesR Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup & WCatalog).
exists tx,log,buf,directory,floor.
split;[exact JournalName|split;[exact Buf|split;[lia|split;[unfold Yah;lia|]]]].
split;[lia|split;[lia|split;[exact Align|split;[lia|split;[lia|exact(conj WGroup WCatalog)]]]]].
Qed.
End QclG.

Module QbPJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import QdV QbX QrB QaA QbT QaB Qcp QbR Qbb Qas QY QT QU QU9 QPB QVo QlY Qau Qan QZ Qap Qb5 Qaj QQ Qage Qa6 Qgr QzA QM5 Qa9 QsQ QDw QaFf Qab QaTG Qai QfU Qbn QbN QJ Qac Qva QaTm QcP Qe4 Qgh Qaa QN Qaq QoD Qar QG Qaz QaO Qad QcV Qbm QaT Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkPO {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor area:
mapped s ->YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Yaah fee,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(Ya1M s t hp hp bs pl rows n bo arr tx log buf cell directory floor area
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YgxK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret area:
let builder:=BuilderKeyBuffer buf in
let base:=YR bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaC]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
YnB t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdC s hp owns(old++fresh))
by(eapply YahB;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h regular(os++fs) ->
forall item,List.In item(os++fs) ->Yat owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Ypk s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaR t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ destruct block.
- exact(Ya6V s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Ya6V s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(Yd5t s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Definition YS5 area(s:state 64 F):=
YaR s bs tx msg fence first owns /\
YnB s bs pl rows count bo arr tx log buf cell directory floor area.

Lemma Yaqq area(s t:state 64 F):
Yl t=Yl s ->YS5 area s ->YS5 area t.
Proof.
intros Frame(Tables & C);split.
- change(YaR(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YVm s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.

Theorem YjZC area(s t:state 64 F)addr:
mapped s ->YS5 area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->YS5 area t.
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(Yaqq area s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YgxK ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yv item)addr(n2w 1)ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(Yaqq area fin t Exit(conj Warm Final)).
Qed.

Theorem YjZx area(s t:state 64 F)addr ret:
mapped s ->YS5 area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YS5 area t.
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(Yaqq area s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YgxK ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaC(Yv item)addr(n2w 1)val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(Yaqq area fin t Exit(conj Warm Final)).
Qed.

End CatalogMessageMarks.

Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem YjZF area(s t:state 64 F)addr rv:
mapped s ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns(YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(Yaqq bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(YjZC bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
(YjZx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
s t addr rv).
Qed.

End OwnedAccountLookup.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).

Theorem YltY input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
refine(YjZF bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm & Catalog)End Ct.
pose proof(YnF en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(YaCL input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YgWx input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem Yfc5 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@Yaqq HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(YltY input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t(eq_trans Exit(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YnF b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(YGD b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Ya1M b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.

Theorem YhfO input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t /\
(forall a,Ykd dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@Yaqq HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(Yfc5 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yc0k input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(YafK input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YVm post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QbPJ.

Module QcLQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7j Qbc4 QbSr Qage QcP QaA QbX Qas Qem Qc4 QiI QdJ QhA QlH Qsw QeU QdU QjO QSj Qcb Qa9 Qbb Qbn QaT Qb5 Qbm Qar Qa4 QbT Qaq Qad Qae QaI QU9 QhU Qq3 QdK QaS Qah QbM Qac QU QY QN QJ Qaf QQ QG.
Import Qva Qmr QbNM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YlKd {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
w2n tx<=w2n tab ->
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros Cover G(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=YR bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YbSm s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(YbSl s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaG(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YF6(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(Yao _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,YA b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(Ydet s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YcdA s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:YaV s bs pl rows n bo arr tx log builder)
by(exact(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdC s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Ypk s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yv r<>tab).
{ destruct(Ybg _ _ _ _ _ Warm(or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(Yj s msg 152=Word(Yv selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yv pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yv(old++fresh)++map Yv pre)
(map Yv post)(Yv selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct(Ybaj s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,Yea s hp directory segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(YmL s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:Yay t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YgU _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads)item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(YoN s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros high post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as <-.
destruct(Ypk t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yaqr s t hp top directory segments segments records zones(YcO area tx)item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QcLQ.

Module QbZd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QbX QrB QaA QbT QbR QCy QbM Qas QbGc QY QT Qah Qb1 Qkj QU Qawj QU9 QaoK QawZ QbKq QbSq QPB QsF QYN Qm7 Qy7 Qau Q9N QcjO Qbpi QbC QaJ9 Qce Qayj Q57 QaA3 Qan QZ Qap QkV Qaj QaNT Qa20 Qbph QNI QaI QQ Qage Qa6 QlT QDw Qb3R Qab QaTG Qai Qbq Qjn QfU Q4B Qarl QJ QaW Qac QcP QKy Qaa QN Qaq QiN Qar QG QAg Qaz QaO QaO6 Qa8f Qad Qbm Qbl QaT QbNM Q7j QbSr QbTt.
Import Qmr Qsw.
Import QbPJ QaTm QcLQ Qva.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

 
Theorem YiLV {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 first ->Yaj copied msg 152 first ->
YaR copied bs tx msg fence first owns ->
YnB copied bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
YnB warmed bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
(forall a,YA tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(YnF copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YbGV copied last child first key bs tx msg fence first owns
(fun s=>YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\(forall a,YA tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\(forall a,YA tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(Ya1M copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(YcO area tx)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(YkPO s t child fee bs pl rows n bo arr tx log buf cell directory floor
(YcO area tx)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(YbR3 s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(YbR3 s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(YbHO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yanc s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(YbHO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yanc s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(YlKd s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(YbSm s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yanc s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(YcdA s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(Ybg s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(Yj s tx(record_offset r)=Word(Yv q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybg s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(Yj s msg 152=Word(Yv w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yv q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YcY1 _ _(Yv q)NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.

Definition YbXX {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached YvJ s Ye3 gate /\(forall a,YA tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended /\
Ya gate(strlit "msg")msg /\Yaj gate msg 152 first /\
YaR gate bs tx msg fence first owns /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\
((raised=false /\YaAF gate ended gate false rv /\
YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB gate bs pl rows n bo arr tx log buf cell directory floor(YcO area tx))
\/ exists end_arm key stop copied last,
reached Ye3 gate Yj8 copied /\(forall a,YA tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(Yj8,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last /\Ya copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
YaR copied bs tx msg fence first(Yag owns key stop) /\
YaV copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB copied bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
Yaj copied msg 152 first /\Yc8 copied child msg /\YaAF gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\
Yl last=Yl fin /\Ya warmed(strlit "daddr")key /\
YaR warmed bs tx msg fence first(Yag owns key stop) /\
YnB warmed bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
(forall a,YA tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem YcOK {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YG child ->Yc8 s child msg ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->Yaj s msg 152 first ->
YaR s bs tx msg fence first owns ->
evaluate(YvJ,s)=(Ydq raised rv,t) ->
YbXX s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YbXX.
change(evaluate(YauX,s)=(Ydq raised rv,t))in Run.
assert(Guard:exists gate ended,reached YauX s Ye3 gate /\
Ya gate(strlit "msg")msg /\Yl gate=Yl s /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply YaVh|eapply YJx];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaV(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YVm s gate bs pl rows n bo arr tx log buf cell directory floor
(YcO area tx)Frame C)as Catalog.
assert(FirstGate:Yaj gate msg 152 first).
{ change(Yaj(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Yc8 gate child msg).
{ change(Yc8(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaR gate bs tx msg fence first owns)
by(change(YaR(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YA tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YG6 gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(YbN _ _ _ _ At)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Ya1M gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc & Cc).
assert(FirstCopied:Yaj copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKy gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YA tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(YcSA gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yaj copied child 168 first).
{ split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YiLV copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrT hp stop owns Al Room).
Qed.

Theorem Yioo input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yag base key stop in
YS5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\
evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\clock fin=clock last /\
YS5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)post /\
(forall a,YA tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrT key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(Yaqq bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
warmed ex eq_refl Catalog)as Before.
destruct(YhfO input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,YA tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yfc6 input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(YbM7 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(Yaqq bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.

Theorem Ylte input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
exists post last YHB,
reached YaF s YvJ post /\
evaluate(YvJ,post)=(Ydq raised rv,last) /\Yl t=Yl last /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB post bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
Yaj post msg 152 first /\Yc8 post child msg /\
YaR post bs tx msg fence first owns /\
(Ybx s msg ->Ybx post msg) /\
(forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq raised rv,end_))in R.
destruct(YEp raised YaF s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,Yct ptr 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YnB ent bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)).
{ exact(YVm s ent bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YhfO input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YVm ef post bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Frame Catalog)|].
assert(TxRecip:forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yfc6 input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand(YbM7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YA tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(YbN _ _ _ _ Next).
+ unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Ybx s msg ->Ybx post msg).
{ apply Ycdz;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem YjOK input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch YvJ post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
YG child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaF,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YbXX post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaR ended bs tx msg fence first base /\
YnB ended bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
YIW post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaN _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaF dispatch Yfn s ->
YaR s bs tx msg fence first base ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),last) ->
YaR ended bs tx msg fence first base /\
YnB ended bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
YIW s ended tx).
{ intros s At Tables Catalog Final.
destruct(YeyR area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaR(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YVm last ended bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(YaLI s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(YaLI s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(YaHF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(YRT start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(YIX post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaN _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yioo input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yag base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YeyK area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YIW done_ tail tx).
{ intros a H0.
pose proof(YzY done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(YaLI done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YaHF done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(YbR3 done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YbHO done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1 & C1 & K1);[| |exact Eval|].
+ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YzY tail bs tx msg fence first owns base Cover AfterTables).
+ exact(YVm tail end_arm bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(YIX post gate ended tx Fit TxGate(YIX gate copied ended tx Fit TxCopied(YIX copied warmed ended tx Fit TxWarm
(YIX warmed done_ ended tx Fit TxDone(YIX done_ tail ended tx Fit TxTail(YIX tail end_arm ended tx Fit(Ycdb tail end_arm tx Frame)K1)))))).
Qed.

Theorem Yi4U input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YIW s t tx /\
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(Ylte input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post & last & value & Post & Continue & Return & Message & _ & New & NewCatalog & FirstPost & HandlePost & WarmPost & _ & TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Post)))as Mp.
pose proof(YcOK post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YjOK input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_ & BoundEnd & TxEnded).
split;[|exact BoundEnd].
refine(YIX s post t tx _ TxRecip TxEnded).
destruct Warm as(h & _ & _ & _ & _ & _ & _ & _ & TF & _ & _ & _).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QbZd.

Module QdGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import QdV QbX QrB QaA QbT QaB Qcp QbR Qbb Qas QY QT QU QU9 QVo QlY Qau Qan QZ Qap Qb5 Qaj QQ Qage Qa6 Qgr QzA QM5 Qa9 QsQ QDw QaFf Qab QaTG Qai QfU Qbn QbN QJ Qac Qva QaTm QcP Qe4 Qgh Qaa QN Qaq QoD Qar QG Qaz QaO Qad QcV Qbm QaT Qcb.
Import QbPJ QPB QcLO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).

 
Theorem YhfQ input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t /\
(forall a,Ykd dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YS5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@Yaqq HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(Yfc5 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yc0k input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(Yepg input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YVm post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QdGk.

Module QdGl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbGb QbCL Qsw QPB Qa6 QVo QfU.
Import QbGf QC0 Qm8 QqA Qby.
Import QbNL QrB QoD Qe4 QBX Qau QzA Qbo QbN Qgh.
Import QbGe.
Import QDw QaFf QbJs QaA Qage QM5 Qem Qrc QqY QdU QdJ Qc4 QbX QhA QeU Qaz Qcp QsQ QbR Qaj Qan Qcs Qai QaB Qaf Qab Qaa.
Import Qb2 QbXf Qa1Q QfN QfW QaN Qbn Qb5 Qa0.
Import Qas.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Q4A QbX Qaz.
Import QA0.
Import QbTs QcIC Qcsn Qf8 QZ Qaq QchU Qbpi QaNT QbN2 Qad.
Import QbSt QbGf QbGe QC0 Qb5 Qbn.
Import Qb3R.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).

 
Theorem YhfS input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\forall a,YA tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yfc3 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(YoV input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(YcGL code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yd8s code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yanc code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End QdGl.

Module QcLR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QbX QrB QaA QbT QbR QCy QbM Qas QbGc QY QT Qah Qb1 Qkj QU Qawj QU9 QaoK QawZ QbKq QbSq QPB QsF QYN Qm7 Qy7 Qau Q9N QcjO Qbpi QbC QaJ9 Qce Qayj Q57 QaA3 Qan QZ Qap QkV Qaj QaNT Qa20 Qbph QNI QaI QQ Qage Qa6 QlT QDw Qb3R Qab QaTG Qai Qbq Qjn QfU Q4B Qarl QJ QaW Qac QcP QKy Qaa QN Qaq QiN Qar QG QAg Qaz QaO QaO6 Qa8f Qad Qbm Qbl QaT QbNM Q7j QbSr QbTt.
Import Qmr Qsw.
Import QbPJ QaTm QcLQ Qva.
Import QbZd QdGk QdGl.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

 
Theorem Yltg input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(YaF,s))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
exists post last YHB,
reached YaF s YvJ post /\
evaluate(YvJ,post)=(Ydq raised rv,last) /\Yl t=Yl last /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnB post bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
Yaj post msg 152 first /\Yc8 post child msg /\
YaR post bs tx msg fence first owns /\
(Ybx s msg ->Ybx post msg) /\
(forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq raised rv,end_))in R.
destruct(YEp raised YaF s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,Yct ptr 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YnB ent bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)).
{ exact(YVm s ent bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YhfQ input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YVm ef post bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Frame Catalog)|].
assert(TxRecip:forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(YhfS input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand(YbM7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YA tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(YbN _ _ _ _ Next).
+ unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Ybx s msg ->Ybx post msg).
{ apply Ycdz;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem Yioq input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->lower<=clock fin ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yag base key stop in
YS5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\
evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\clock fin=clock last /\
YS5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)post /\
(forall a,YA tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrT key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(Yaqq bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
warmed ex eq_refl Catalog)as Before.
destruct(YhfQ input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,YA tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(YhfS input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(YbM7 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(Yaqq bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcO area tx)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.

Theorem YjOM input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch YvJ post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->lower<=clock ended ->
YG child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaF,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YbXX area post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaR ended bs tx msg fence first base /\
YnB ended bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
YIW post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaN _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaF dispatch Yfn s ->
YaR s bs tx msg fence first base ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),last) ->
YaR ended bs tx msg fence first base /\
YnB ended bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) /\
YIW s ended tx).
{ intros s At Tables Catalog Final.
destruct(YeyR area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaR(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YVm last ended bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(YaLI s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(YaLI s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(YaHF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(YRT start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(YIX post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaN _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yioq input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yag base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YeyK area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YIW done_ tail tx).
{ intros a H0.
pose proof(YzY done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(YaLI done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YaHF done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(YbR3 done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YbHO done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1 & C1 & K1);[| |exact Eval|].
+ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YzY tail bs tx msg fence first owns base Cover AfterTables).
+ exact(YVm tail end_arm bs pl rows n bo arr tx log buf cell directory floor(YcO area tx)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(YIX post gate ended tx Fit TxGate(YIX gate copied ended tx Fit TxCopied(YIX copied warmed ended tx Fit TxWarm
(YIX warmed done_ ended tx Fit TxDone(YIX done_ tail ended tx Fit TxTail(YIX tail end_arm ended tx Fit(Ycdb tail end_arm tx Frame)K1)))))).
Qed.

Theorem Yi4W input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(YaF,s))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell directory floor(YcO area tx) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaR t bs tx msg fence first owns /\YIW s t tx /\
YnB t bs pl rows n bo arr tx log buf cell directory floor(YcO area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(Yltg input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post & last & value & Post & Continue & Return & Message & _ & New & NewCatalog & FirstPost & HandlePost & WarmPost & _ & TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Post)))as Mp.
pose proof(YcOK area post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YjOM input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(TablesEnd & BoundEnd & TxEnded).
split;[exact TablesEnd|split;[|exact BoundEnd]].
refine(YIX s post t tx _ TxRecip TxEnded).
destruct Warm as(h & _ & _ & _ & _ & _ & _ & _ & TF & _ & _ & _).
pose proof(w2n_lt fence);lia.
Qed.

End HistoryHeaderArea.
End QcLR.

Module Qb4K.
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
Import alignment.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import words.
Import Qau Qaj Qab Q98 QawT QiN.
Import QlV QjB Qh0 Qci QCy QjN QY QT Qkj Qan Qbg QFx QaM QaQ QAf Qa6 QVs Qfc QmN Qai Qaf QJ Qcn Qac Qcl Qft Qaa QN Qar QG Qad Qbl Qae QcX.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QzA Qavg QZ QhG QQ QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QbR Qva QbPJ Qmr QH5 QbKq QaNT Qa20 Qbph QaI QaVx Qsw QbM Qas QcP Qaz QaA QcLR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem YkeX input ctxt s0 k out sys s post z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
evaluate(Ytn,z)=(None,x) ->Yx z=Yx post ->Ya z(strlit "snapshot")snap ->
reached QG.entry_call start Ycq x ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->Yaj s msg 152 first ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) ->
YaR x bs tx msg fence first owns /\
YnB x bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) /\YIW s x tx.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan.
pose proof(Yn _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached Yax s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YC QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
 
assert(Ready:YaR post bs tx msg fence first owns /\YnB post bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) /\YIW s post tx).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yx post=Yx finish ->mapped finish ->
YaR finish bs tx msg fence first owns ->YnB finish bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) ->YIW s finish tx ->
YaR post bs tx msg fence first owns /\YnB post bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) /\YIW s post tx).
{ intros finish Domain Byte Eq Mf G C Tk.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
pose proof(f_equal fst Eq:memory post=memory finish)as Em;pose proof(f_equal snd Eq:globals post=globals finish)as Eg.
pose proof G as(h & o1 & f1 & w1 & Hp & Al & Hi & _).
assert(Fr:table_heap_frame finish post h h).
{ constructor;try assumption;try lia;try now rewrite Eg.
- unfold Yo;rewrite Eg;exact Hp.
- intros;now rewrite Em. }
destruct(YaXE finish post h h bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcO area tx)owns Cover Mf G C Fr ltac:(now rewrite Eg)ltac:(now rewrite Eg))as(Gp & Cp).
split;[exact Gp|split;[exact Cp|]].
intros a Ha;rewrite Em;exact(Tk a Ha). }
destruct(YaQ YI preparation s)as(work & W).
destruct(YCh s post work(proj1 Ms)Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data Ms Group Scan(fun _ _=>eq_refl)).
- pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Yca depth child 112 Md Record);[lia|reflexivity]).
destruct(YO5 false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(Yn _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(Yn _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(Yn _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(YaXE s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcO area tx)owns Cover Ms Group Scan Fr ltac:(now rewrite G)ltac:(now rewrite G))as(Own & Bound).
assert(Slot1:Yaj dispatch msg 152 first)
by(destruct Slot0 as(Dm & Cm);split;[now rewrite D1|unfold Yj in *;now rewrite Dt]).
assert(Args:YfK dispatch msg bs)by(unfold YfK,Yj in *;now rewrite Dt).
assert(Handle:Yc8 dispatch child msg)by(unfold Yc8,Yj in *;now rewrite G,Dt).
assert(Slot:Yaj dispatch child 112 msg)
by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Mc);apply(Yca dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:Yf0 dispatch(child+n2w 168)%w).
{ apply(Yue start s depth dispatch lower child _ M
(Yad _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaF,dispatch)))).
{ pose proof(YaN _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:Yj dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
destruct(Yi4W area input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out(Yn _ _ _ _ _ _ Sub Site)Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Bound Slot1 Prior Saved Eval EndCut)as(Ge & Tx & Ce).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _(YP _ _ _ _ Eval Mc)Ge Ce _).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal Yx End:Yx(Yl finish)=Yx(Yl ended)).
+ intros a Ha;rewrite <-Dt;apply Tx;destruct Ha as[Ha|Ha];[now left|right].
destruct Ha as(j0 & tb & Ij & Gj & Ca);exists j0,tb;split;[exact Ij|split;[unfold Yj in *;now rewrite Dt|exact Ca]]. }
 
destruct Ready as(Tables & Reads & Tk).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yaxq input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec & Cur & Bottom & Room).
pose proof(YOm s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbE _ _ _ _ _ _ Ea Ew Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in Hi;lia. }
assert(Mp:mapped post)by exact(YP _ _ _ _ Prep Ms).
assert(Fr:table_heap_frame post x hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
unfold Yo;rewrite Gl;exact Hp. }
destruct(YaXE post x hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcO area tx)owns Cover Mp Tables Reads Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl))as(Gx & Cx).
split;[exact Gx|split;[exact Cx|]].
intros a Ha;rewrite <-(Tk a Ha),<-Mz;apply Keep;intro Eq.
assert(Below:w2n a<scratchStart).
{ destruct Ha as[In|Hd];[exact(proj1(YaLI s bs tx msg fence first owns a 0 Group In ltac:(lia)))|].
pose proof(proj1(YaHF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Hd));lia. }
subst a;rewrite Yq in Below by lia;lia.
Qed.
End Qb4K.

Module QclH.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY QZ QbD QaW Qsw QaI.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD Qake Qft Qbo Qkj Qfc Qafu QmN QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Theorem Ygbb input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process after last frame msg te tx log buf address fence first,
reached body sys Ycl process /\reached Ycl process Yax after /\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
opened_child_layout after frame /\Yj after frame 112=Word msg /\Yg4 after msg te /\
YcR after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK after msg bs /\Yc8 after frame msg /\
YLk after tx log address /\w2n YF<=w2n bs /\Yah bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YkRm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(process & mid & frame & msg & te & wrapper & returned & before & last0 & packet & tx & log & buf & directory & floor & fence & first
& (address & Fields) & _ & Wr & _ & ToProcess & Body & _ & _ & _ & _ & _ & Time & _ & Msg & Empty & Order & Front & _ & _ & _ & _ & Group & Active & Inputs & _).
pose proof(Yn _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site From))as Root.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(YdgE input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Empty Group Fields Body Time)
as(after & last & Visit & RunTail & _ & _ & _ & Layout & _ & Link & Env & _ & hp & Post & Fr & _ & Warm).
pose proof(YBJ process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(YNe process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter
(conj(YYP process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End QclH.

Module QdGm.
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
Import QaA QaB QT Qb1 Q7u Qad4 QbF QaE Qaj QbN5 Qa20 QjD QbK QQ QaQ Qab Qai Qbq QeG Qaf QJ Q3v Qbs Qcl Qft Qaa QN QaaO QG Qam Qbl QZd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ylut input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
reached Yax after Ycq s ->lower<=clock s ->YD s child ->
evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->YjC s child ->
reached Ycq s driver head ->
YcR after bs pl rows n bo arr tx log builder msg fence first ->
YLk after tx log address ->YIW after s tx ->YbtM s log ->
YFl head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(Yn _ _ _ _ _ _ After At)as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(YdVP after after s bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)address(fun _ _ H=>H)
Tables(YcsD _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Fields(YlEs after tx)Keep
(YbN _ _ _ _ At)Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YUF input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec & Fr & Cur & Floor & Gap).

destruct(YeEu _ _ _ Run)as(next & Call & Tail).
assert(Step:reached Ycq s YDi next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaB drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(YcW next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached Ycq s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:Ybd s)by exact(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdJ child)by(apply YkS;rewrite<-(proj2 Ms);apply(Yca s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YggO s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.

pose proof(YVj sys actual head(YN _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ Path Rhead)(Yn _ _ _ _ _ _ Path Visit))as Same.
now rewrite <-Same.
Qed.
End QdGm.

Module Qcwt.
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
Import QaA QbHc Qci QbR QY QT Q7u QaK8 QZ QaE Qaj Qa20 Qbph QaN QaM QQ QbG0 QaQ Qfc QmN Qab Qai QfU QhJ Q6h QeG Qaf QagQ QJ Qag QcLP QdGm Qcl Qft QhL Qaa QN QaaO Qaq QY3 QG.
Import Qac QdH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yhf5 input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Yaq out ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),last) ->
reached Yax after Ycq s ->lower<=clock s ->YD s child ->
evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->YjC s child ->
reached Ycq s driver head ->
opened_child_layout after child ->Yj after child 112=Word msg ->Yg4 after msg te ->
YcR after bs pl rows n bo arr tx log builder msg fence first ->
YLk after tx log address ->
(forall depth dispatch ended v,reached preparation after YaX depth ->
Yx depth=Yx after ->reached YaX depth YaF dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaF,dispatch)=(Some(panSem.Return v),ended) ->YIW dispatch ended tx) ->
YFl head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YaU1 after head(proj1 Ma)(Yn _ _ _ _ _ _ At Visit))as(q & Hit).
destruct(YaQG after q(proj1 Ma)Hit)as(post & Prep).
assert(Ready:reached Yax after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite Y4u,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u & fin & Path & Launch & _ & End).
pose proof(YaSs sys u s(YN _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ After Launch)(Yn _ _ _ _ _ _ After At))as Same;subst u.
pose proof(Yn _ _ _ _ _ _ Root(YpP after))as Here.
destruct(Yaxq input ctxt s0 k lower after D U Saved Here
(N.le_trans _ _ _ Time(YaH _ _ _ _ At)))as(rec & Cur & Bottom & Room).
pose proof(YOm after post(proj1 Ma)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfW _ _ _ _ _ Path)as(z & Snap & Data).
destruct(YSD post z rec(YN _ _(proj1 Ma)_ _ Ready)Key Snap)as(G & Words).
injection Data as Mt Gt.
destruct(Ykex after post child msg te tx Ma Layout Link Empty Prep Keep)as(K & J).
refine(Ylut input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address
D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite <-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
unfold YA in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(YaHF after bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)a(fun _ _ O=>O)Tables Header)). }
intro Eq;subst a;rewrite Yq in L by lia;lia.
- pose proof(Yn _ _ _ _ _ _ To After)as A.
destruct(YQs start out s after _ _(proj1 M)Out(Yn _ _ _ _ _ _ A At)A)as(EJ & EC).
destruct Fields as(_ & _ & Zero & Name & Cap & _).
unfold YbtM;rewrite EJ,EC;split;[rewrite <-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End Qcwt.

Module Qc6X.
Import Qva.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb1 Qwd QsJ QaNT Qa20 QQ QaQ QdH Qfc QmN Qab QaH Qbq QfU QJ Qag Qaa Qay.
Import Qac.
Import Qar QNI Qgp QlH QdJ Qjj QiI Qa4 Qaq QbM Qad Qaf QN QY.
Import Qlq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YcoY {F}(s t:state 64 F)dir ceiling:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall hp,Yo s hp ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YdE s dir ceiling ->YdE t dir ceiling.
Proof.
intros M D B G Ac Ix Frame(hp & parts & records & zones & Dir & Pieces & Idx & Lists).
pose proof(proj1 Dir)as H.
assert(Top:Yo t hp)by(unfold Yo;now rewrite G).
assert(Keep:forall b len,Yea s hp dir parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len P a(L & R);destruct(YmL _ _ _ _ _ _ Dir b len P)as(_ & _ & End).
apply(Frame hp H);lia. }
exists hp,parts,records,zones;split.
- exact(YoN s t hp hp dir parts parts records zones Dir M D B Top
(N.le_refl _)(or_introl eq_refl)Ac Keep).
- split.
+ intros b len P;exact(Pieces b len(YvN s t hp hp dir parts parts records zones Dir Keep b len P)).
+ split;[|exact(Yc5Y s t hp dir parts records zones ceiling Lists Keep)].
intros item Name(Lo & Width & Wide & Content)b len P;rewrite Ix in Name.
refine(Idx item Name(conj Lo(conj Width(conj Wide _)))b len P).
refine(Yfr t s hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros x n a S(L & R);destruct(YgU _ _ _ _ _ _ Content Lo Wide x n S)as(_ & _ & End).
symmetry;apply(Frame hp H);lia.
Qed.

Lemma Yf7T {F}(s t:state 64 F)child msg te area:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YdE s dir area) ->
(forall depth dispatch ended v,reached preparation s YaX depth ->
Yx depth=Yx s ->reached YaX depth YaF dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaF,dispatch)=(Some(panSem.Return v),ended) ->
forall dir,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord dir) ->YdE ended dir area) ->
forall dir,FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->YdE t dir area.
Proof.
intros M(Rec & Ev & _)Link(Size & _ & Env & Zero)Run Seed Keep dir Account.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(YaQ YI preparation s)as(k & Work).
destruct(YCh s t k(proj1 M)Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;rewrite Gl in Account.
exact(YcoY s t dir _ M D B ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl) (fun _ _ a _=>f_equal(fun m=>m a)Mem)(Seed dir Account)). }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en & last & v & Site & Init & Call & End).
specialize(Keep depth en last v At ltac:(unfold Yx;now rewrite Mem,Gl)Site Init Call).
pose proof(path_mapped _ _ _ _ Md Site)as Me.
pose proof(YP _ _ _ _ Call Me)as Ml.
assert(G:globals t=globals last)by(rewrite Names;exact(f_equal(@globals _ _)End)).
rewrite G in Account.
refine(YcoY last t dir _ Ml _ _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)_(Keep dir Account)).
- rewrite D.
exact(eq_trans(proj2 M) (eq_sym(proj2 Ml))).
- destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & Byte & _).
rewrite B,Byte,(f_equal(@be _ _)Init:be en=be depth).
symmetry;exact(QNI.reached_byte_order _ _ _ _ At).
- intros hp H a L0;rewrite Back;exact(f_equal(fun x=>memory x a)End).
Qed.
End Qc6X.

Module QcLS.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Import Qb4J Qgp QbtU.
Import Qlq Qva QaVx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Theorem Yi51 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:
YhR sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Ycl process ->
FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->
YdE process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yezi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & owner & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(Yc6H wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet(plan owner)Mw Message Region Field Lo G
(YVm call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)
as(en & mid & frame & hp & top & Seen & _ & _ & _ & Tables & Scan).
assert(en=process)by exact(YblL sys en process(proj1(path_mapped _ _ _ _ M At))
(Yn _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T & _).
rewrite Ts in T;injection T as <-.
destruct Scan as(h & parts & records & zones & Dir & _ & _ & _ & _ & _ & Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as <-.
exists h,parts,records,zones;auto.
Qed.
End QcLS.

Module Qb4L.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbR QCy QbM Qas QY QT Qkj Qb7 Qau QbC QZ QkV Qaj Qa20 QNI QaI QQ QaQ QdH Qyu QbhQ QDw Qab Qai QfU Qa0X Qaf QagQ QJ QaW Qac Qag QbZd Qft Qaa QN QiN QG QbaR Qad Qbo Qbl QU5.
Import QcLS Qgp Qlq Qsw.
Import Qva QaVx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Theorem Yey6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:
YhR sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->
YdE x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof C as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof(Yi51 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea
D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)Lim)as Tight.
destruct(YgGV input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(plan tx)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs Tight Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YLP sys x after(YN _ _(proj1 Mo)_ _ Site)).
- exact(Yn _ _ _ _ _ _ X(YpP x)).
- exact(Yn _ _ _ _ _ _ AtTail(YpP after)). }
subst x.
pose proof Wa as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
rewrite Ts in Tx;injection Tx as <-.
destruct Ca as(h & parts & records & zones & Dir & _ & _ & _ & _ & _ & Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as <-.
exists h,parts,records,zones;auto.
Qed.
End Qb4L.

Module Qaj1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbR QCy QbM Qas QY QT Qkj Qb7 Qau QbC QZ QkV Qaj Qa20 QNI QaI QQ QaQ QdH Qyu QbhQ QDw Qab Qai QfU Qa0X Qaf QagQ QJ QaW Qac Qag QbZd Qft Qaa QN QiN QG QbaR Qad Qbo Qbl QU5.
Import Qb4L Qlq Qgp Qsw.
Import Qva QbPJ QaVx Qmr.
Import Qc4.
Open Scope N_scope.

Lemma Yd3F {F}(s:state 64 F)bo arr pl rows n bs cell:
YbO s bo arr pl rows n bs cell ->
YhR s(YcO(fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(YcoI s bo arr pl rows n bs cell S hp dir H A)as(h & ps & rs & zs & D & B & I & Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(YCT s(YOb hp) (YcO(fun _ _=>True)hp)ad _ _
(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.

Lemma YbbT {F}(s:state 64 F)dir tx area:
YdE s dir(YcO area tx) ->Yx0 s dir(w2n tx).
Proof.
intros(h & ps & rs & zs & D & B & I & _);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Theorem Yf7K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:
YhR sys(YcO area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x YaX depth ->Yx depth=Yx x ->
reached YaX depth YaF dispatch ->Yl dispatch=Yl depth ->
evaluate(YaF,dispatch)=(Some(panSem.Return v),ended) ->YIW dispatch ended transaction /\
(forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->
YdE ended directory(YcO area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(YaQt input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YLP sys x after(YN _ _(proj1 Mo)_ _ Site)).
- exact(Yn _ _ _ _ _ _ X(YpP x)).
- exact(Yn _ _ _ _ _ _ AtTail(YpP after)). }
subst x.
pose proof Wa as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
rewrite Ts in Tx;injection Tx as <-.
pose proof Ca as(_ & _ & _ & _ & (_ & Ac & _) & _).
pose proof(Yey6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory(YcO area)SeedArea
D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca)Lim)as Tight.
pose proof(YpP after)as Prep.
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaN _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaN _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.

pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Yf0 dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaN _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yue start after depth dispatch lower child _ M
(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))
ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YsU child(proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.

pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
pose proof Wa as(hp0 & old & fresh & warm & Ptr & Ali & Hi & _).
assert(Top:Yo depth hp0)by(unfold Yo;now rewrite Globals).
pose proof(YbN _ _ _ _ Depth)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(YaXE after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor
msg fence first(YcO area tx)owns Cover Ma Wa Tight Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yae false))Globals))as Kept.
destruct(Yaqq bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(YcO area tx)depth dispatch DispatchFrame Kept)as(WarmE & Bound).
assert(Ready:YfK dispatch msg bs).
{ change(YfK(Yl dispatch)msg bs);rewrite DispatchFrame;change(YfK depth msg bs).
unfold YfK,Yj in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite DispatchFrame;change(Yc8 depth child msg).
unfold Yc8,Yj in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:Yaj dispatch msg 152 first).
{ change(Yaj(Yl dispatch)msg 152 first);rewrite DispatchFrame.
change(Yaj depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold Yj in F'|-*;now rewrite Mem]. }
destruct(Yi4U area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)De Dl Ready WarmHandle SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep & h & endParts & endRecords & endZones & Dir & _ & _ & _ & _ & _ & Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as <-.
exists h,endParts,endRecords,endZones;auto.
Qed.

Theorem Yey0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x YaX depth ->Yx depth=Yx x ->
reached YaX depth YaF dispatch ->Yl dispatch=Yl depth ->
evaluate(YaF,dispatch)=(Some(panSem.Return v),ended) ->YIW dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(Yf7K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v
_(Yd3F sys bo arr pl rows n bs cell S)D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End Qaj1.

Module QcLT.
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
Import QaA QbR QCy Qas QY QT Qkj QU Qb7 QcD Qaci Q8I Qan QZ QaI QaQ Qa6 QlT Qfc QmN Qai Qake Qaf QagQ QJ Qft Qaa QN QG Qad Qbo QU5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Theorem Yi5X input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x post child m te0 transaction lg buffer edge top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->
opened_child_layout x child ->Yj x child 112=Word m ->Yg4 x m te0 ->
YfK x m bs ->Yc8 x child m ->
YcR x bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)m edge top ->
Yah bs transaction ->w2n YF<=w2n bs ->
evaluate(preparation,x)=(None,post) ->
Ya x(strlit "msg")m /\Ybx post m.
Proof.
intros D start Out Site U P Cut Run S CellFit Hit Lay MsgSlot Empty Inputs Handle Group Order Floor Prep.
destruct(Ylua input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & frame & msg & te & wrapper & tx & log & buf & address & fence & first & ak & hpP &
Wr & Pr & Body & Time & Msg & Env & Active & W & Fields & S152 & S160 & E1 & E2 & Hp & L1 & L2 & L3).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Wr Pr)))as Root.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x0 f args b ls sh Pairs At Call Ent Enough;exact(U p x0 f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x0 sp fp A B;exact(P tag x0 sp fp A ltac:(lia))).
destruct(YdgE input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Env Active Fields Body Time)
as(after & last & Visit & RunTail & _ & (rec & Cur & Rs & Rd) & (_ & Name) & Layout & _ & Link & _ & _ & hp & Post & Fr & _ & _).
pose proof(YBJ process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp W Fr)as ActiveAfter.
destruct Fr as[Hb Ha _ _ _ _ Dom _ Keep].
assert(Eh:hp=hpP)by(unfold Yo in *;rewrite Hp in Hb;injection Hb as E0;exact(eq_sym E0));subst hp.
assert(Slot:forall off t,off+8<=176 ->Yaj process msg off t ->Yaj after msg off t).
{ intros off t Lo0(Dm & Cm);split;[rewrite Dom;exact Dm|unfold Yj in *;rewrite Keep;[exact Cm|]].
rewrite Yq by(pose proof(w2n_lt hpP);lia);lia. }
assert(Root0:forall t,w2n t+88<=w2n hpP ->Yd5 process t ->Yd5 after t).
{ intros t Fit0 E0;unfold Yd5,Yj in *;rewrite Keep;[exact E0|].
rewrite Yq by(pose proof(w2n_lt hpP);lia);lia. }
pose proof(Yn _ _ _ _ _ _ Out Site)as Sys.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(x=after).
{ apply(YLP sys x after C).
- exact(Yn _ _ _ _ _ _ Hit(YpP x)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Wr(Yn _ _ _ _ _ _ Pr Visit))(YpP after)). }
subst x.
pose proof(proj1(proj2 Lay))as E;rewrite(proj1(proj2 Layout))in E;injection E as <-.
rewrite Link in MsgSlot;injection MsgSlot as <-.
split;[exact Name|].
pose proof(proj2(Slot 152 first ltac:(lia)S152))as Wa.
pose proof(proj2(Slot 160 ak ltac:(lia)S160))as Wz.
destruct(YcGf after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top first Group Wa(Root0 first ltac:(lia)E1))
as(h1 & a & H1 & Ta & A & Small).
destruct(Yd9M after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top ak Group Wz(Root0 ak ltac:(lia)E2))
as(h2 & z & H2 & Tz & Z).
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
destruct(YdM0 152(or_introl eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h1 a D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Ta ltac:(rewrite A;exact Wa)H1(fun _=>Small)Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepA & _).
destruct(YdM0 160(or_intror eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h2 z D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Tz ltac:(rewrite Z;exact Wz)H2 ltac:(intros F;discriminate F)Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepZ & _).
change(w2n msg+176<=w2n(theWord(Yj post msg 152)) /\w2n(theWord(Yj post msg 152))+88<=w2n(theWord(Yj post msg 160))).
rewrite KeepA,KeepZ,A,Z;exact(conj L1 L2).
Qed.
End QcLT.

Module QalI.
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
Import QaB Qb1 Q7u Qad4 QbF Qaj QbN5 QjD QbK QQ Qab Qbq Q3v Qbs Qam Qbl QZd.
Import QaA QbHc QbR QCy Qas QY QT Qah Qkj Qb7 QLk Q8I Qan QaE Qa20 QclH QbG0 QaQ Qa6 Qfc QmN Qai QfU Q6h QeG Qaf QagQ QJ QaW Qag Qcwt Qcl Qft Qaa QN QaaO QG QU5.
Import Qac QdH.
Import QZ QhJ Qc6X Qb4L Qaj1 Qgp QbN4 QbM Qae Qad.
Import QcLT QlT QU.
Import Qlq Qmr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key(strlit "ts")Yar7 Yax=true.
Proof. vm_compute;reflexivity. Qed.

Local Example catalog_start_keys:
YaRX(strlit "bal_accounts")=true /\ YaRX(Yae false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YaBB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log dir area:
YhR sys(YcO area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached Ycq launch driver head ->
(forall hp,Yo launch hp ->w2n hp<=scratchStart) ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
YdE head dir(YcO area tx) /\
(forall m,Ya after(strlit "msg")m ->Ybx head m).
Proof.
intros SeedArea D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Cap Account.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ M _ _ Sys)as C.
pose proof(YN _ _ C _ _ Tail)as A.
destruct(Ygbb input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & OldFloor & Order).
assert(other=after).
{ apply(YLP sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(YpP other)).
- exact(Yn _ _ _ _ _ _ Tail(YpP after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(Ydm5 after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & Words & Gl & Dom & Byte)].
{ destruct(YaU1 after head A(Yn _ _ _ _ _ _ At Head))as(q & Hit).
destruct(YaQG after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(YaSs sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as FrameEq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yam _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(YQs start out after sys _ _ M Out(Yn _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(YaN _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
assert(Map:mapped start)by exact(conj M(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys Tail)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ma.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(path_mapped _ _ _ _ Map Entry)as Ms.
destruct(YUF input ctxt s0 k lower launch child D U1 P1 Entry Time Active)as(r & Fr & Cr & Floor & Bound).
pose proof(YOm after post A Prep(strlit "cur_cont")(or_intror eq_refl))as K.
rewrite Gl,K,Cur in Cr;injection Cr as <-.
assert(Lim:forall d,FLOOKUP(globals post)(strlit "bal_accounts")=Some(ValWord d) ->YdE post d(YcO area tx)).
{ refine(Yf7T after post child msg te(YcO area tx)Ma Layout Link Empty Prep _ _).
- intros d Name;exact(Yey6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx d(YcO area)SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Name).
- intros depth dispatch ended v Depth Data Hit SameFrame Eval.
exact(proj2(Yf7K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx depth dispatch ended v area SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Depth Data Hit SameFrame Eval)). }
assert(Ready:forall d,FLOOKUP(globals launch)(strlit "bal_accounts")=Some(ValWord d) ->YdE launch d(YcO area tx)).
{ intros d Name;rewrite Gl in Name.
refine(YcoY post launch d _(YP _ _ _ _ Prep Ma)Dom Byte
ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl)_(Lim d Name)).
intros hp H a L;assert(Hi:w2n hp<=scratchStart)by(apply Cap;unfold Yo;now rewrite Gl).
apply Words;intro E;subst a;rewrite Yq in L by(pose proof(w2n_lt child);lia);lia. }
destruct(YeEu _ _ _ Call)as(next & Start & Rest).
assert(Step:reached Ycq launch YDi next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Start]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaB drive(panLang.Return(Var Local(strlit "child")))next launched _ eq_refl Rest)as(back & Drive & ReturnLast).
destruct(YcW next back None _ _ Drive)as(q & ds & rt & retvalue & drvlast & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd Look)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached Ycq launch driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(EmptyL:Ybd launch)by exact(YeD input ctxt s0 k _ _ launch(strlit "evm_empty")D Entry ltac:(cbn;auto)).
assert(Cells:YdJ child)by(apply YkS;rewrite<-(proj2 Ms);apply(Yca launch child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
assert(Eq:head=actual).
{ exact(YVj sys head actual C(Yn _ _ _ _ _ _ Site Head)(Yn _ _ _ _ _ _ Site Rhead)). }
subst head.
assert(CurL:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl,K,Cur.
destruct(Yb2l launch next child rec Ms Active CurL Floor Bound Cells EmptyL(or_introl Quiet)Start)as(Low & Heap & _ & Domain & OrderB).
pose proof(YaWD launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj1 catalog_start_keys)Start)as Ac.
pose proof(YaWD launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj2 catalog_start_keys)Start)as Ix.
change(FLOOKUP(globals next)(strlit "bal_accounts")=Some(ValWord dir))in Account;rewrite Ac in Account.
split.
{ refine(YcoY launch actual dir _ Ms Domain OrderB Heap Ac Ix _(Ready dir Account)).
intros hp H a L;apply Low;specialize(Cap hp H);lia. }
intros m LocalMsg.
destruct(Yi5X input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after post child msg te _ _ buf fence first
D Out To U P Cut Run Prior Cell Tail Layout Link Empty Inputs Handle Tables Order OldFloor Prep)as(Name & Warm).
unfold Ya in Name,LocalMsg;rewrite Name in LocalMsg;injection LocalMsg as <-.
destruct Tables as(hp & os & fs & warms & _ & _ & Hi & _ & _ & _ & Fit & Top & _).
change(w2n Yy)with scratchStart in Hi.
refine(YqU post actual msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros a[_ End];change(memory next a=memory post a).
rewrite Low by lia;apply Words;intro E;subst a.
rewrite Yq in End by(pose proof(w2n_lt child);lia);lia.
Qed.
End QalI.

Module QclI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QlV Qh0 Qr2 Q8w QY Qcc QaE QaD QaQ Qa6 Qcy Qai QeG QJ Qac QgK Qi0 Qax9 QcY QN QaaO Qaq Qar QG QcX.
Import Qam Qbs QQ QhG Qcl Qe4 Qax8 QaxA.
Import QbR Qva QbPJ Qmr QH5 QbKq QaNT Qa20 Qbph QaI QaVx Qsw Qas QcP Qaz QaA QcLR.
Import QbM Qb1 Qad4 QbF QjD QbK Qbq QbN4 Qbo QalI QVx Qb4K.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Lemma YljA input ctxt s0 k lower s y head child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->
YD s child ->YjC s child ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YUF input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec & Fr & Cur & Floor & Bound).
assert(Empty:Ybd s)by exact(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdJ child)by(apply YkS;rewrite<-(proj2 Ms);apply(Yca s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yb2l s y child rec Ms Active Cur Floor Bound Cells Empty(or_introl Quiet)StartRun)as(Low & Heap & Tables & Domain & Byte).
intros a L;change(memory(Yl head)a=memory s a);rewrite Head;exact(Low a L).
Qed.

 
Theorem YljB input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->
YD s child ->YjC s child ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell dir floor area ->
YaR head bs tx msg fence first owns /\
YnB head bs pl rows n bo arr tx log buf cell dir floor area /\
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head Cover Own Scan.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YUF input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec & Fr & Cur & Floor & Bound).
assert(Empty:Ybd s)by exact(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdJ child)by(apply YkS;rewrite<-(proj2 Ms);apply(Yca s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yb2l s y child rec Ms Active Cur Floor Bound Cells Empty(or_introl Quiet)StartRun)as(Low & Heap & Tables & Domain & Byte).
pose proof(YaWD s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun:FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))as Ac.
pose proof(YaWD s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun:FLOOKUP(globals y)(Yae false)=FLOOKUP(globals s)(Yae false))as Ix.
assert(BsKey:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by exact(YaWD s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun).
assert(TsKey:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by exact(YaWD s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Fy:table_heap_frame s y hp hp).
{ constructor;try assumption;try lia.
- unfold Yo in *;now rewrite Heap.
- intros a L;apply Low;change(w2n hp<=scratchStart)in Hi;lia. }
destruct(YaXE s y hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
area owns Cover Ms Own Scan Fy Ac Ix)as(Gy & Cy).
split;[change(YaR(Yl head)bs tx msg fence first owns);rewrite Head;exact Gy|].
split;[exact(YVm y head bs pl rows n bo arr tx log buf cell dir floor area Head Cy)|].
intros a L;change(memory(Yl head)a=memory s a);rewrite Head;exact(Low a L).
Qed.
End QclI.

Module QdGn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qb9C Qbwp Qblp Qb9B QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Import Qcsv.
Import Qa21 QcFx QbXn QbXz QOL Qaff QaB QgM Qah QlG.
Import Qcsw QmD QXX Qav8.
Local Opaque Yi guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.






 


 


 


Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\YeFL x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 


End RecordRead3.
End QdGn.

Module Qbxu.
Import panProps.
Import Qdy QY QaN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qpr QbvY QaWH QpX Qpo QpR QiO Qcs QhV Qan Qac Qew Qa8 Qa6 Qaz Qah QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YfcM.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import SourceSemantics.
Import Qapm Qir Qq2 Qbz Qai QbG QI8 Qaj Qau.
Lemma YbRq {F}(start owner:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body owner ->Ya owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(YaSc start owner cell(proj1 M)Owned Target)as(name & Member & Bind).
destruct(Yhfw start owner(proj1 M)Owned)
as(entry & final & ret & last & At & Run & Frame & OwnerPath & Code & Prefix).
destruct(Yc6o start entry final name ret Member M Base At Run)
as(ptr & nib & Name & Nib & Al & Nlo & Sp).
assert(Key:keeps_key name YC7 YBU=true).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
symmetry;exact(proj2(Yam _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal(@globals 64 F)Frame).
rewrite <-GlobalEq,OwnerKey,Bind in Name;injection Name as <-.
exact Al.
Qed.




Import QdGn Qv2.
End Qbxu.

Module Qy0.
Import Qk2.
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
Import QaA QcjG Qbb Qvd Qew Qas QY QT QU QblM QbC Qan QZ Qfn QaIn Qagz QavT QapK QdL QKs QasJ QMQ Qai Qbn QJ Qac QbW Qzi Qes Qix Qaa QDZ QTr QaG QaR QN Qaq Qar QG QsV Qi4 Qad Qa4 Qbm Qcb.
Open Scope N_scope.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
Local Opaque evaluate Yi guestAst.

 
Definition YeIm {F}(s:state 64 F)bs(tx:word 64)(X:word 64->N->Prop) :=
forall h r,Ybb s h r ->Yj s bs 72=panSem.Word(Yv r) ->
forall b len,YV r b len ->w2n b<w2n tx ->X b len.

Definition mark_step {F}(s t:state 64 F)bs tx :=
forall X,YeIm s bs tx X ->YeIm t bs tx X.

Lemma YKJ {F}(s t:state 64 F)bs tx:
Yl t=Yl s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r(Base & Width & Wide & Live)Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 _)E).
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
- refine(Ylh t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl
(eq_sym(f_equal(@memaddrs 64 _)E)) (eq_sym(f_equal(@be 64 _)E))_).
intros;now rewrite Mem.
- unfold Yj in *;now rewrite Mem in Slot.
Qed.

Lemma YkSe {F}(s:state 64 F)(hp:word 64)top r q b k:
Ybb s top q ->Yv q=Yv r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
YV q b k ->YV r b k \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min & Ak & An & Ao & End & Shape).
destruct Shape as(pos & next & live & slots & ((F0 & N0 & O0) & K0 & K1 & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.

Lemma Yb3q {F}(s t:state 64 F)bs tx h top r q:
Ybb s h r ->Yj s bs 72=panSem.Word(Yv r) ->
Ybb t top q ->Yj t bs 72=panSem.Word(Yv q) ->
w2n tx<=w2n h ->Yv q=Yv r ->
(q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(Ya6 t top hp q u Q Ru Same).
subst u;destruct(YkSe t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.

Theorem Yhca input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X en dir packet) ->
Ydc en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\YA b n a) ->
(forall h,Yo en h ->w2n bo+72<=w2n h) ->
(forall addr,Ya en(strlit "addr")addr ->YmU en tx addr) ->
YTO start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YTm en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YD7 bs r b n ->YS b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybg en bs _ _ YaC Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yv q))in Field.
assert(q=r)by(apply(Ya6 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YS in *;lia. }
pose proof(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YP9 true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->YmU g tx addr ->evaluate(YP9 true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer & SlotField & Indexed)Get Time.
exact(proj1(proj1(Ydo0 input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(Yn _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(Yhh true)pre ->Tables pre ->Yo pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->YS b n buf 64) /\YCY pre h buf Z /\YZ pre bs tx msg fence first owns /\Yje pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z & B & Diff0 & NewLive & C & Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb)C)))). }
destruct(Yg13 input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret
D Sys At U Pair Ret RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites
ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Final & _).
exact(Yb3q en t bs tx hp h r q(YaO en hp r Ready) (proj2 Bind)
(proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final)))ltac:(lia)Eq Loc).
Qed.

Lemma YD3 {F}(s u t:state 64 F)bs tx:
mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.

Lemma Ybuv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yje s bs tx msg owns X ->Yb0 X s t ->mark_step s t bs tx.
Proof.
intros((h & os & fs & ws & H & _ & _ & BT & TF & _ & _ & _ & _ & _ & B & T & W & Group & _) &
hp & parts & records & zones & old & fresh & index & _ & _ & Bl & _ & _ & Ready & _)Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(Yz6 _ _ _ Bl YaC ltac:(apply in_or_app;right;now left))
as(r & I & (_ & Field) & _).
change(Yj s bs 72=panSem.Word(Yv r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(Yz6 _ _ _ B YaC ltac:(apply in_or_app;right;now left))
as(other & J & (_ & Nm) & _).
change(Yj s bs 72=panSem.Word(Yv other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:Yj t bs 72=panSem.Word(Yv r)).
{ rewrite <-Field;unfold Yj.
assert(InBs:YA bs 80(bs+n2w 72)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover(bs+n2w 72)%w(or_introl InBs))
as(b & k & A & C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(YE0 s t hp top r q(YaO s hp r R)
Q(eq_sym Addr)_).
intros a C.
assert(Cell:YhQ bs tx msg((os++fs)++ws)a).
{ right;right;right;exists other,(Yv r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj(or_introl(conj Eq eq_refl))C). }
destruct(Cover a Cell)as(p & l & A & D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r(YaO s hp r R)Field b len Seg Early).
Qed.
End Qy0.

Module QBr.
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
Import Qbx Qbb QY QZ QMQ Qa9 Qac QbW QakC QaG QN QPz Qaq Qar Qi4 Qare QaO QaT Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YaMw {F}(s t:state 64 F)bs :=
forall spec,List.In spec block_rows ->forall z h br,Yay z h br ->
Yj s bs(record_offset spec)=panSem.Word(Yv br) ->
Yb0(YV br)z s ->
Yj t bs(record_offset spec)=panSem.Word(Yv br) /\
Yb0(YV br)z t.

Lemma YhL4 {F}(s:state 64 F)bs:YaMw s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.

Lemma YhL3 {F}(s u v:state 64 F)bs:
Yl v=Yl u ->YaMw s u bs ->YaMw s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(Yj(Yl v)bs(record_offset spec)=panSem.Word(Yv br) /\
Yb0(YV br)z(Yl v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.

Lemma YfvS {F}(s u v:state 64 F)bs:
YaMw s u bs ->YaMw u v bs ->YaMw s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm & K).
exact(B spec I z h br R Nm K).
Qed.

Lemma YcgG {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s hp r) ->
List.NoDup(map Yv((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->Yb0(scan_kept s bs tx(os++fs))s t ->
YaMw s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(YaH0 s t _ bs 80(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))
ltac:(pose proof(Yacj spec J);lia)Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & T & ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(Yz6 _ _ _ B spec J)as(q & I & (_ & Stamp) & _).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:YV br(Yv br)88)by(left;auto).
pose proof(proj2(Yc1 z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->Yj s(Yv br)i=Yj z(Yv br)i).
{ intros i Low;unfold Yj;apply(Old _ _ _ Head).
unfold YA;rewrite Yq by lia;lia. }
assert(Same:br=q).
{ pose proof(Yqh s hp q(Rd q Incl))as Read.
rewrite <-Addr in Read;unfold YAQ,YMC in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(Yqh z h br(YaO z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans(Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+ destruct Bound as((_ & M) & _);change(Yj s bs 72=panSem.Word(Yv mark))in M.
change(Yv q<>theWord(Yj s bs 72));rewrite M.
rewrite <-!List.app_assoc in ND;apply(YaGM prefix _ q mark ND I);now left.
+ destruct(Yz6 _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))
as(codeRow & Ic & (_ & Code) & _).
change(Yj s tx 40=panSem.Word(Yv codeRow))in Code.
change(Yv q<>theWord(Yj s tx 40));rewrite Code.
rewrite <-List.app_assoc in ND.
apply(YaGM(prefix++[mark])_ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End QBr.

Module Q6v.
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
Import Qbb QY QMQ Qa9 QBr Qx6 QTr QN QPz Qar Qare QaO Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YaR2 {F}(mid s:state 64 F)bs tx sources:
w2n bs+72<dimword 64 ->Yqs mid s bs tx sources ->
YaMw mid s bs.
Proof.
intros Fit(h & os & fs & Bl & _ & Ready & _ & Keep)spec J z h0 br R Name Old.
pose proof(eq_trans(YaH0 mid s _ bs 72(record_offset spec)Keep
(or_introl(conj eq_refl eq_refl))(Yacj spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(Yz6 _ _ _ Bl spec J)as(cur & InB & (_ & B) & _).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur(or_introl InB))as I.
assert(Same:cur=br).
{ refine(YE0 z s h0 h br cur(YaO z h0 br R)
(Ready cur I)(eq_sym Addr)_).
intros a C;refine(eq_trans(Keep(Yv br)88 a _ C)
(Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End Q6v.

Module Q6w.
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
Import Qbx Qbb QY QZ QMQ Qa9 Qac QbW QakC QaG QN QPz Qaq Qar Qi4 Qare QaO QaT Qcb.
Import Qy0 Q6v Qbco QbA QTr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Ygnj {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s hp r) ->
List.NoDup(map Yv((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->Yb0(scan_kept s bs tx(os++fs))s t ->
(forall r,List.In r os ->Yv r=Y8(memory s)bs 72 ->Yay s hp r) ->
(forall r,List.In r os ->Yv r<>Y8(memory s)tx 40 ->
forall a,YA(Yv r)88 a ->memory t a=memory s a) ->
mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(Yz6 _ _ _ Bl YaC ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Stamp) & _).
change(Yj s bs 72=panSem.Word(Yv q))in Stamp.
rewrite(YaH0 s t _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl))ltac:(lia)Fit),Stamp in Field.
injection Field as Addr.
assert(Q:Yay s hp q).
{ apply(Fresh q I);change(Yv q=theWord(Yj s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(YE0 s t hp h q row(YaO s hp q Q)
R(eq_sym Addr) (Header q I _)).
destruct(Yz6 _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))
as(codeRow & Ic & (_ & Code) & _).
change(Yj s tx 40=panSem.Word(Yv codeRow))in Code.
change(Yv q<>theWord(Yj s tx 40));rewrite Code.
rewrite <-List.app_assoc in ND.
apply(YaGM os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q(YaO s hp q Q)Stamp b len Seg Early).
Qed.
End Q6w.

Module QP8.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qbf6 Qar QbM Qcb QbW Qae.

Import QK0 Qaq Qxh.
Open Scope N_scope.

 
Definition Ydbm(dir buf limit:word 64)(keep:word 64->N->Prop)b len :=
w2n dir<=w2n b /\ w2n b+len<=w2n limit /\ YS b len buf 64 /\
forall p k,keep p k ->YS b len p k.

Definition YwR {F}(s:state 64 F)dir buf limit keep :=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b len,YV ix b len ->Ydbm dir buf limit keep b len.

Lemma YlnN {F}(s t:state 64 F)dir buf limit keep:
Yq0 s t ->YwR s dir buf limit keep ->
YwR t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0 & P & G & I);exact(W h0 r P G I).
Qed.

Lemma YaR3 {F}(s:state 64 F)dir buf limit keep:
YwR s dir buf limit keep ->YLt s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L & U & _);auto.
Qed.




Lemma YcCN {F}(s:state 64 F)dir buf limit keep hp ix:
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->(forall b len,YV ix b len ->Ydbm dir buf limit keep b len) ->
YwR s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya6 s hp h ix q(YaO s hp ix Ready)(YaO s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End QP8.

Module QclJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qf8 QnS QbM Qas QiI QY QT Qah QarM QNj QaPV QbC QZ QQ Qa6 QP8 QbA Qbf7 Qzi Qix QaG Qaq Qar Qaz Qxh Qazk QaEb QaAQ QaBl QaKC QaO Qad Qa4 Qbm QaT.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem Yd5h(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybb s hp r ->Yj s tx 40=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YwR s dir buf tx reserve ->
w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Y8(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yblt hp top X Y) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\ Yq0 s t /\ YwR t dir buf tx reserve /\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(Yeiz s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & FM & MF & FP & _ & Ts & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,YV q p size ->YS key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qf8.active_key_region)S)as Ap.
unfold YS in *;lia. }
destruct(YaM6 s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Top as(top & Pt & Al & Grow).
assert(Addr:Y8(memory s)tx 40=Yv q).
{ unfold Y8;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yv q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Live:Yay t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0 & Wi & Wide & Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(Yfr s t hp top _ _ _(table_lanes item)_ Old(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(YgU _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo & Size & End).
destruct(Window b len Seg)as(Left & Right & _);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(Ytj s hp q c k Row Src);left;lia. }
destruct Accounts as(_ & Base & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
split;cycle 1.
{ split;[exact(YatX s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YcCN t dir buf tx reserve top item NamedT Live(Span hp item H Named Ready60))|].
unfold Y8;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq & _)& _);destruct Dir as(_ & _ & LD & _);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:YabI s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(Yalx X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End QclJ.

Module QdGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbC Qb5 QaL QMQ Qy0 Qes QUI QxM QasT Qbf QbX QaQ4 QaA QY QbW QaT Qa9 QZ QaO QU Qa4 Qas QaG Qvd QaVc Q3n QQ QG QN Qbn Qbm Qcb Qbb Qar Qaq QJ QaR QXn Qad Qbx QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ygni {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall h r,Yo t h ->Yay t h r ->Yj t bs 72=Word(Yv r) ->
exists hp,Yo s hp /\Yay s hp r /\Yj s bs 72=Word(Yv r)) ->
mark_step s t bs tx.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & index & H & _ & Bl & _ & _ & Ready & _)Back X Prev h r R Name b len Seg Early.
destruct(Yz6 _ _ _ Bl YaC ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Stamp) & _).
change(Yj t bs 72=Word(Yv q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0 & _ & R0 & Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(Ya6 t h hp r q R
(YaO t hp q Q)Addr).
subst r;exact(Prev h0 q(YaO s h0 q R0)Slot b len Seg Early).
Qed.

Theorem YhuI {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(YaBJ s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Rest).
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,Yay s hp r ->(forall b len,YV r b len ->YS buf 64 b len) ->YAQ t(Yv r)=YAQ s(Yv r)).
{ intros rr Rdy A;assert(S:YV rr(Yv rr)88)by(left;auto).
pose proof(Yc1 s hp rr _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv rr)off=Yj s(Yv rr)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YS in A;lia. }
unfold YAQ,YMC;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yv q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ(or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,YV q b len ->YS buf 64 b len)
by(intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)).
assert(E:r=q)by(rewrite <-(Yqh t h r Rt),<-Id,(Same q Live Away);exact(Yqh s hp q(YaO s hp q Live))).
subst r;exact(Cov hp q(YaO s hp q Live)S).
Qed.
End QdGo.

Module Qccm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXK QWn QajF Qbnf QaA QnS Qcp QxM QbM Qvd Q3n Qeb Qbzi Qas Qrc QdU QiI QT Qah Q6F QU QbC Qan QZ Qaj QaLI QaQ4 Qfn QQ Qcs Qab Qai ProtectedGlobal QJ QbW QP8 QbA Qbf7 Qa6P Qzi Qix Qcm Qaq Qar QG Qxh Qazk QaEb QaSu QaAQ QaBl QCo Qad Qa4 Qcb Qaun QfN QfW.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.

Local Abbreviation allocation:=(Yhh false).
Theorem YdeM(reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->YAy s bs X ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YwR s dir buf tx reserve ->evaluate(p,s)=(None,t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X t dir packet) /\Yq0 s t /\ YwR t dir buf tx reserve /\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfl3 s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(YaBJ s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
assert(Ret:Yay t hp item).
{ destruct Ready60 as(Base & WidthI & Wide & Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold Ydbm,YS in *;unfold YA in C;lia. }
split;[|split;[exact(YatX s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YA,YS in *;lia.
- apply(YcCN t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold Y8;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & Tx & _).
rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem Yhpx(reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Ygy s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->forall b len,YV ix b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YbA s msg ->YwR s dir buf tx reserve ->YAj s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\
Yq0 s t /\ YwR t dir buf tx reserve /\YAj t /\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(YcGq initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(YdQW initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>YabI s hp dir registry R ks ns ord half parts records zones b len \/ YV item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,YtV keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(Yalx X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yat(YtV keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Ybb0 _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(Yac8 initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:Yay t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold Ydbm,YS in *;unfold YA in C;lia. }
split;[|split;[exact(YatX s t hp top item H Named Ready60 NamedT Ret)|split;[exact(YcCN t dir buf tx reserve top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YoN s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:YabI s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YA,YS in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya6 t h top st item(YaO t h st Rs)(YaO t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=Ydt ix arrays).
{ apply(Ya6 t h top ac _(YaO t h ac Ra)(YaO t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv ix)))by(rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(YbU8 s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Y8;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem Yhpy(reserve:word 64->N->Prop)input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->YdB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X en dir packet) ->
YwR en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X last dir packet) /\ Yq0 en last /\ YwR last dir buf tx reserve /\Y8(memory last)tx 40=Y8(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(YfmL input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YcGB input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(Yhk after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:Yvr dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YjH en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in *;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yae true)=Some(ValWord(Yv item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:Yay last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base & W & Wide & Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir & _);pose proof(YgU _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD & _);apply Keep;unfold YA in C;lia. }
split;[|split;[exact(YatX en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(YaY1 last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YoN en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:YabI en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(YcCG X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yalx X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_ & _ & End).
apply Keep;unfold YA in C;lia.
- exact(YcCN last dir buf tx reserve next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Y8;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h & os0 & fs0 & ws0 & Ptr & A & Lim & BT & TF & FM & MF & FP & _);
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qccm.

Module QbZe.
Import Qy0 QdGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import alignment.
Import panLang.
Import Qb9X Qb9Y QbXK QWn QbaT Qa8x QbgD Qch1 QaBV QaLM Qch2 QbSJ QaA QnS Qa9w Qb2S Qb9z Qcp QbR Qbb QxM QbM Qvd Q3n QbgC Qbzi Qew Qas QhO QiI QY QT Qah Q6F QU QlY Qau QbC Qan QZ Qaj Qfn QaVc Q9f QAH QaHu QbC1 QYY QQ QKs Qcs QQA Qab Qai QaFC Qip Qaf QJ QaW Qac QbW QP8 Qccm QbA Qbf7 QapZ QUI Qzi Qes Qix Qmy Qaa QDZ QaG QN QMP Qaq Qar QG Qxh Qazk QaEb QaAQ QaBl QaO Qad Qa4 Qbm QaT Qcb.
Open Scope N_scope.
 
Lemma Y0l {F}(s t:state 64 F)dir buf tx reserve:
Yl t=Yl s ->YwR s dir buf tx reserve ->YwR t dir buf tx reserve.
Proof. intros E;exact(YlnN s t dir buf tx reserve(YB5 s t E)). Qed.

Theorem YhpE(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Ygy s t X in mapped s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
(forall h r,Yo s h ->Yay s h r ->Yv r=dst ->forall c k,YV r c k ->X c k) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YwR s dir buf tx reserve ->YawV s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
(br=YaC ->mark_step s t bs tx) /\
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\
Yq0 s t /\ YwR t dir buf tx reserve /\YawV t dst /\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yc44 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Ycyt s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(Yeeg s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item0 & Named & Width60 & Ready60 & Guard) & IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(Ybg s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya6 s hp hp r item(YaO s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yv item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv item0))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:Yay t top item0).
{ destruct Ready60 as(Base & Wi & Wide & Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(L & Size0 & End).
apply(YjU s t hp r key value rv(YaO s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(YeZ(YV item0)r)(Ybb0 r item0 Separated)b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0 & os0 & fs0 & ws0 & Ptr & _ & _ & Low & High & FM & MF & FH & _).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(Yb3q s t bs tx hp top r q(YaO s hp r Ready)_(YaO t top q New)_ ltac:(lia) (eq_trans IdT(eq_sym Id))Origin).
- rewrite Id;exact D.
- rewrite IdT;change(Yj s bs 72=Word dst)in D;rewrite <-D;unfold Yj.
apply(W bs 80);[left;left;left;left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(YatX s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(YcCN t dir buf tx reserve top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:YabI s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(Yalx X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L & Size0 & End).
apply(YjU s t hp r key value rv(YaO s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(YeZ(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya6 t h top ix' item0(YaO t h ix' ReadyI)(YaO t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya6 t h top r' q(YaO t h r' ReadyR)(YaO t top q New));congruence).
subst ix' r';exact(YbU8 s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Y8;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & TF & _);unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YlMF(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
YwR s dir buf tx reserve ->YawV s(Y8(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
mark_step s t bs tx /\
Yq0 s t /\YwR t dir buf tx reserve /\YawV t(Y8(memory t)bs 72) /\Y8(memory t)tx 40=Y8(memory s)tx 40 /\exists Y,(forall b len,X b len ->Y b len) /\YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\
forall h r,Yo t h ->Yay t h r ->Yj t bs 72=Word(Yv r) ->forall b len,YV r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h & os & fs & ws & _ & _ & _ & BL & TL & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)rv(proj1 M)Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(YHG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yo en h ->Yay en h r ->Yv r=Yv q ->forall b len,YV r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yo(Yl en)hp)in P;now rewrite Entry in P|change(Yay(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Y8(memory s)bs 72=Yv q)by(change(theWord(Yj s bs(record_offset YaC))=Yv q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(YhpE reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaC spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Y0l s en dir buf tx reserve Entry Span)(Yb36 s en _ Entry Away)Body)
as(MarkStep & FinalIx & Origin & SpanF & ApartF & ReadF).
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(Yc44 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaC spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final & W & top & row & Hp & R & Id & All).

set(Y:=Ygy en fin X)in *.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Y8(memory t)bs 72=Yv q).
{ change(Y8(memory(Yl t))bs 72=Yv q);rewrite Exit;unfold Y8;change(theWord(Yj fin bs 72)=Yv q);rewrite Cell;change(theWord(Yj en bs(record_offset YaC))=Yv q);rewrite D;reflexivity. }
split;[exact(YD3 s en t bs tx(YKJ s en bs tx Entry)(YD3 en fin t bs tx(MarkStep eq_refl)(YKJ fin t bs tx Exit)))|].
split;[exact(YDH s en t(YB5 s en Entry)(YDH en fin t Origin(YB5 fin t Exit)))|].
split;[exact(Y0l fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(Yb36 fin t _ Exit ApartF)|split]].
- change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YHG fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:Yay fin hp r)by(change(Yay(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yv r))by(change(Yj(Yl t)bs 72=Word(Yv r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya6 fin hp top r row(YaO fin hp r Rf)(YaO fin top row R));change(Yj en bs 72=Word(Yv q))in D;congruence).
subst r;exact All.
Qed.
Theorem Yd5j(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
YwR s dir buf tx reserve ->YrR s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step s t bs tx /\
Yq0 s t /\YwR t dir buf tx reserve /\ YrR t bs /\ Y8(memory t)tx 40=Y8(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje s bs tx msg owns X ->Yje t bs tx msg owns Y) /\YKt s t /\YcI8 t bs Y /\YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YoL block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(YKJ s t bs tx Eq)|]. split;[exact(YB5 s t Eq)|]. split;[exact(Y0l s t dir buf tx reserve Eq Span)|split;[exact(YKc s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Y8(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YQF s t bs tx msg owns X Eq)|];split;[exact(YFa s t Eq)|split;[exact(YaTx s t bs X Eq Cover)|]];exact(YHG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YHG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yo en h ->Yay en h r ->Yj en bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yo(Yl en)hp)in Hp;now rewrite Entry in Hp|change(Yay(Yl en)hp r)in R;now rewrite Entry in R|change(Yj(Yl en)bs 72=Word(Yv r))in S;now rewrite Entry in S]. }
destruct(YlMF reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(Y0l s en dir buf tx reserve Entry Span)(proj2(YKc s en bs Entry InitialSep))Exec)as(MarkStep & OriginM & SpanM & ApartM & WM & Y & Ext & Reg & Block).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root To),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YceC en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(YceK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(YceJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(Yhpy reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YHG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(Y0l fin before dir buf tx reserve Next SpanM)RunW ltac:(lia))as(Done & OriginW & SpanW & WW).
assert(SepF:YrR fin bs)by(exact(conj(Yack en fin Am OriginM(proj1(YKc s en bs Entry InitialSep)))ApartM)).
assert(SepW:YrR last bs).
{ apply(Yao3 before last bs OriginW);[|exact(Yach last bs tx msg fence first owns(proj1 Done))|exact(YKc fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0 & Ptr & R & B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0 & Ptr & R & N1);exact(Older h0 r Ptr R(or_intror N1)). }
split.
{ exact(YD3 s en t bs tx(YKJ s en bs tx Entry)
(YD3 en fin t bs tx MarkStep
(YD3 fin before t bs tx(YKJ fin before bs tx Next)
(YD3 before last t bs tx
(Ygni before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done)Bw)
(YKJ last t bs tx Exit))))). }
split;[exact(YDH s en _(YB5 s en Entry) (YDH en fin _ OriginM(YDH fin before _(YB5 fin before Next) (YDH before last _ OriginW(YB5 last t Exit)))))|].
split;[exact(Y0l last t dir buf tx reserve Exit SpanW)|split;[exact(YKc last t bs Exit SepW)|split]].
{ change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-Entry;change(Y8(memory last)tx 40=Y8(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yd7B en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YQF s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YQF last t bs tx msg owns Y Exit).
exact(Yd79 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YQF fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YBD s en t(YFa s en Entry)(YBD en fin t _(YBD fin before t(YFa fin before Next)(YBD before last t _(YFa last t Exit))))).
- exact(YceC en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(YceK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(YaTx last t bs Y Exit);intros hp r H R S.
destruct(YceJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0 & P0 & R0 & S0).
exact(YaTx fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YHG last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.

Theorem YlMM(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
(forall h r,Yo s h ->Yay s h r ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YwR s dir buf tx reserve ->YrR s bs ->evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx /\
Yq0 s t /\YwR t dir buf tx reserve /\YrR t bs /\Y8(memory t)tx 40=Y8(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje s bs tx msg owns X ->Yje t bs tx msg owns Y) /\YAy t bs Y /\YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
assert(SgT:=YHG s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->Yay g h r ->Yj g bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(Yay(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yv r))in S;now rewrite En in S]. }
destruct(Yd5j reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y0l s g dir buf tx reserve En Span)(YKc s g bs En InitialSep)Read ltac:(lia))as(MarkStep & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,Yo a h ->FLOOKUP(globals a)(Yae false)=Some(ValWord(Yv r)) ->Yay a h r ->forall b len,YV r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YBD s g a(YFa s g En)(YBD g m a Origin(YFa m a After))h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
pose proof(YbsY input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Yd7 g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (Ynm s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YHG m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YKc m a bs After SepM)as SepA.
destruct(Yhpx reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(Ynm m a msg After Sep)(Y0l m a dir buf tx reserve After SpanM)(proj1 SepA)Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(YcGq start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (Ynm m a msg After Sep)Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:YrR z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Yach z bs tx msg fence first owns(proj1 DoneI))as(tab & Cell).
change(Yv r=theWord(Yj z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(YbTd start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold Yo in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yv r=theWord(Yj a bs 72));now rewrite B0. }
split.
{ exact(YD3 s g t bs tx(YKJ s g bs tx En)
(YD3 g m t bs tx MarkStep
(YD3 m a t bs tx(YKJ m a bs tx After)
(YD3 a z t bs tx
(Ygni a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI)
(YbTd start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc))
(YKJ z t bs tx Exit))))). }
split;[exact(YDH s g _(YB5 s g En) (YDH g m _ OriginM(YDH m a _(YB5 m a After) (YDH a z _ OriginS(YB5 z t Exit)))))|].
split;[exact(Y0l z t dir buf tx reserve Exit SpanZ)|split;[exact(YKc z t bs Exit SepZ)|split]].
{ change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-En;change(Y8(memory z)tx 40=Y8(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)After). }
exists(Ygy a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YQF m a bs tx msg owns Y After(Track(YQF s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yd64 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yq8 m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yd7 m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (Ynm m a msg After Sep)Alloc Y Ca)as Cz.
apply(YQF z t bs tx msg owns _ Exit).
exact(YeHl z bs tx msg owns Y(Ygy a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YHG z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yazw z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(YbTd start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yq8 m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yd7 m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(YaTx m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya6 z hp top r ix(YaO z hp r R)(YaO z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem Yhpz(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y u dir packet) /\ YwR u dir buf tx reserve /\YrR u bs /\Y8(memory u)tx 40=Y8(memory en)tx 40 /\Yq0 en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy en bs X ->Reg en X ->
aligned 3 buf ->YbA en msg ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step en t bs tx /\
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje en bs tx msg owns X ->Yje t bs tx msg owns Y) /\YAy t bs Y /\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx /\Reg a X /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns X) /\YAy a bs X /\YbA a msg).
set(Post:=fun a=>mark_step en a bs tx /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns Y) /\YAy a bs Y /\Reg a Y).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T & Span & S & W & OrU);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y0l u v dir buf tx reserve E Span)(conj(YKc u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YDH en u v OrU(YB5 u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(Hist & T & Cx & Mk & A);split;[exact(YD3 en a b bs tx Hist(YKJ a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj(fun Ce=>YQF a b bs tx msg owns X E(Cx Ce))(conj(Yazw a b bs X E Mk)(Ynm a b msg E A)))). }
assert(After:forall a b,Yl b=Yl a ->Post a ->Post b).
{ intros a b E(Hist & Y & Ext & Cx & C & T);split;[exact(YD3 en a b bs tx Hist(YKJ a b bs tx E))|]. exists Y;exact(conj Ext(conj(fun Ce=>YQF a b bs tx msg owns Y E(Cx Ce))(conj(Yazw a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(After(Yl t)t(eq_sym(Id t))).
refine(YbDk false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj(YKJ en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable)))))Run).
- intros a(Hist & T & Trk & I0 & _);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist & (Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(YdeM reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YbBF a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YrR b bs).
{ apply(Yao3 a b bs Origin);[|exact(Yach b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))).
split;[exact(YD3 en a b bs tx Hist(YhuI a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _(conj Cb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YbBE a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib))by(rewrite(YkW input ctxt s0 k out a _ D Root OA),<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yq2 false)a)in Reach;pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist & (Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(YlMM reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep & Origin & SpanB & SepB & WB & Y & Ext & Step & Covered & Done).
split;[exact(YD3 en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))))).
Qed.
End QbZe.
