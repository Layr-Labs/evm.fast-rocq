From Candidate Require Import ProofBatch0127 ProofBatch0126 ProofBatch0100 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0081 ProofBatch0075 ProofBatch0034 ProofBatch0014 ProofBatch0036 ProofBatch0058 ProofBatch0001 ProofBatch0121 ProofBatch0066 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0065 ProofBatch0002 ProofBatch0128 ProofBatch0123 ProofBatch0125 ProofBatch0082 ProofBatch0013 ProofBatch0086 ProofBatch0047 ProofBatch0122 ProofBatch0062 ProofBatch0044 ProofBatch0003 ProofBatch0092 ProofBatch0095 ProofBatch0080 ProofBatch0023 ProofBatch0120 ProofBatch0124 ProofBatch0057 ProofBatch0098 ProofBatch0096 ProofBatch0067 ProofBatch0063 ProofBatch0085 ProofBatch0025 ProofBatch0084 ProofBatch0070 ProofBatch0022 ProofBatch0018 ProofBatch0035 ProofBatch0089 ProofBatch0045 ProofBatch0046 ProofBatch0011 ProofBatch0099 ProofBatch0097 ProofBatch0090 ProofBatch0012 ProofBatch0077 ProofBatch0055 ProofBatch0056 ProofBatch0103 ProofBatch0060 ProofBatch0111 ProofBatch0078 ProofBatch0083 ProofBatch0091 ProofBatch0021 ProofBatch0004 ProofBatch0076 ProofBatch0093 ProofBatch0073 ProofBatch0088 ProofBatch0040 ProofBatch0108 ProofBatch0019 ProofBatch0071 ProofBatch0072 ProofBatch0051 ProofBatch0026 ProofBatch0110 ProofBatch0104 ProofBatch0010 ProofBatch0059 ProofBatch0106 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0052 ProofBatch0053 ProofBatch0049 ProofBatch0087 ProofBatch0102 ProofBatch0094 ProofBatch0101 ProofBatch0069 ProofBatch0118 ProofBatch0109 ProofBatch0028 ProofBatch0061 ProofBatch0020 ProofBatch0068 ProofBatch0074 ProofBatch0042 ProofBatch0119 ProofBatch0041 ProofBatch0043 ProofBatch0116 ProofBatch0050 ProofBatch0005 ProofBatch0064 ProofBatch0009 ProofBatch0114 ProofBatch0079 ProofBatch0115 ProofBatch0105 ProofBatch0113 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module QAL.
Import QzY Qdr.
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
Import Qef Qar QY QT Qet Qly Qan QaJ Qf5 QbM Qaj QaC Qrk QQ QbP Qab Qai QJ Qcd Qac QcXh QcXi QcOQ QcXl QwE QcOf Qni QhH QeN Qaa QN QkE QG Qaz QtX Qee QlF QaW Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiZU sel ws kb root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
eval a Yaq=Some(ValWord(n2w op)) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot a u bs tx.
Proof.
intros D start builder Work High Front Before After Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(YiVr cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb sel Ma Before After(or_introl Op)Fetch Body _).
intros e t r At Eq Run Flow _.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Yff d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiDn input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(YiDH input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(YeV t ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
refine(YiZE cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r
D Work Front Before After Seed High Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros w mid v Hit Live Launch Test[->|(ex& ->)].
- destruct(YiZT cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site Hit Body Low Fr Gap Journal Live Launch Test)
as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&SeedZ&Call&Exit&Snap).
destruct(YiZO cacheTag ws kb sel input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv
D Work Front Before After U P Site Body Low Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)as(Pin&Step).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Pin)
(YdZ w last mid bs tx Exit(Yci w z last bs tx Snap Step))).
- exact(YiZS cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex
D Work High Before After U P Site Hit Body Low Journal Live Launch Test).
Qed.
End TrackCache.
End QAL.

Module QcXm.
Import QzY Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiZV input ctxt s0 k lower(x u:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X0 owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybm(Ya5(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->Y7 x bs tx msg fence first owns ->
receipt_journal a bs pl rows n bo arr tx log builder msg fence first ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yad x ev ->Y8 a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X0 ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X0/\Qdr.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op RuntimeAtX
(Tables&_&Before&After&ActWarm&IxLive&CallerLinks&Jname&_)Store C Nest X Buf Arena K Target Chain Ready Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yen x a ev eq_refl Buf)as Pb.
pose proof(proj1 X)as Ex.
pose proof(YpS bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_&Links&W1&W2).
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
pose proof Tables as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(Yy4 input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)
as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct(CallerLinks bs tx Bs Ts)as(Fields&Rows&_).
refine(YiZU cacheTag X0 ws kb root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first buf op
D Work KeyGap(proj1 Work)Before After Fetch U P Site Op Call Low Nest X Arena Pb Lay Target Chain Ready _ _ Jname Fields Rows Seed).
- rewrite !Ybp;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c&cr&r&t&_&_&_&_&_& (floor&Access) &L&H).
intros h Ptr.
destruct(YxN a bs tx h msg fence first owns c floor r t(Ya1 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)
as(A&_&_&_&Ra&_).
exists r;split;[rewrite A,L;apply Ybp|exact Ra].
Qed.
End TrackCache.
End QcXm.

Module Q9C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcO Qxg QbcN QbcK QTC QbRK Qb8 Qpa QYd QPy Qb3 QaJ Qap QAX Qf5 QQ QFc QbRJ Qab QcM7 QbEz Qao QJ Qac QcRi Qaa QaI QN QAh QPu QbRI QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem YiZW(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrD(YeA op)e P ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
YfR x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
YE1(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTE op Op)as(Cut&Only&Scan&_).
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrD(YKB op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6f op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6h op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YE1(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YgJ op)site)eqn:Mk.
- apply YgBY in Mk;subst site;destruct Here as(_& <-).
apply(Y59 x ev ls Fe(proj1 Px));exact(Y6u x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTG op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgcN op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiL6(paid_tail op)_ e mid x(YgJ op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(YgcH op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y6u x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
End Q9C.

Module QcXn.
Import Qdr Qux.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Q3s Qxg Qef Qb6 QPx Qar QxQ Qb8 QY QT Qkd Qax Qet Qan QaJ QZ QbU QAX QbY Qbr Qf5 QbM QaC QaU Qrk QRP QpW QQ QbT QjE QbP Qab Q0U QVp Q7g Qai Qao QJ Qbw Qac Qag Q8h Q7H Q9C Q5w QDv QhH Qaa QaI QN QG Qad QPu QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YiZX input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(YeA op)h site x ->YN site f args ->
reached YA s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->
Yb6 x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx) ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->QPx.sender_site site=true) ->
YiYo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark YbX(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(YQM input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Enter Eval Good.
destruct(YgI YbX _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiYt cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Wm:Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZW s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiYr cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
pose proof(Yn _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiYg x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Yb6 x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yp1 h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YQq f W Ne Nw).
- intro Kind.
refine(Y2S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QcXn.

Module QcXo.
Import Qdr Qux.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qbdj Qbdl QTH Qbb8 Q7r QbXs QbXy QxQ QT Qfb Qb3 QaJ Qap Qbr QaF Q0y QaC QaU Qbq QpW QaN QQ QbT Qai Qcu QJ Qac Qag Qni QhH Qaa QN QG Qkl Qav Qa6.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiZY input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s x bs tx in
(forall pre result,evaluate(before_mark YbX(Yh f0),h)=(result,pre) ->YaW result ->
rjbL h ev rec pre/\Layout pre) ->
(forall pre u en mid val,
evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbX target u(Yh f0)h) ->
Yy pre=Yy u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybn en ->YF en ev ->Yy en=Yy u ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YEh u en ->rjbL h ev rec pre ->Layout pre ->Layout mid) ->
Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcD s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->YrI pre t ev ->
Layout t/\Ycj t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(Yj9 pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ykx pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split;[exact(YiTM cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L)|exact(Yci s pre t bs tx Snap(YiTV cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path))]|].
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygft h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L).
destruct(Reject t LiveP L(YX9 t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(YrI pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Yv4 input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybn,en))as[res z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Ygg8 f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Back Pin)
(YdZ s mid t bs tx Back Snap)).
Qed.
End Loss.
End TrackCache.
End QcXo.

Module Q4c.
Import QH6 Qux Qdr.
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
Import alignment.
Import Parameters.
Import Qmw QCx Q0T QPx QSF QxQ QY QT Qb3 Qap QbU Qbr QbM QaC Qbq QpW QQ QjE Qao Qbw QDv QhH Qvu QN Qav Qa6.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque evaluate Yi guestAst.

Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Ypg h x ev).
Lemma YiZZ f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay h ev rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad h ev ->Y8 h ->Layout h ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->QPx.sender_site site=true) ->
YiYo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark YbX(Yh f0))site f args) ->
evaluate(before_mark YbX(Yh f0),h)=(r,pre) ->YaW r ->
rjbL h ev rec pre/\Layout pre/\Qdr.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiYn h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Qdr.account_snapshot h x bs tx).
assert(Move:forall x y,Yo2 x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yyp cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Yci h x y bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ykx h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y8 pre) /\
record_words h pre rec).
{ refine(YgZT h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)
as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Yci h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yjj h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
End TrackCache.
End Q4c.

Module QcXp.
Import QOu Qdr Qux.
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
Import alignment.
Import Parameters.
Import Q5h Q7r QPx QxQ QY QT Qh7 Qb3 Qet Qan QaJ QbU Qbh QbY Qbr QaF Qf5 QbM QaC QaU Qbq QpW QaN QQ QjE QbP Qab Qai Qcu Qao QJ Qbw Qac Qag Qni QcXo Q4c QDv QhH Qvu QN QG Qd8 Qi8 Qkl Qad Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiZa input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->QPx.sender_site site=true) ->
YiYo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark YbX(Yh f0))site f args) ->
(forall pre u en mid val,
evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbX target u(Yh f0)h) ->
Yy pre=Yy u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybn en ->YF en ev ->Yy en=Yy u ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YEh u en ->rjbL h ev rec pre ->YoD en ev rec ->YaK en ev rec tail ->
Y8 en ->Qb3.Yay en ev rec ->
(exists stop,Yo mid stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
Layout en ->Layout mid/\account_snapshot en mid bs tx) ->
(Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Seed Buf Arena Wr Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
assert(Ah:Y8 h)by(unfold Y8,YaL;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
assert(Prefix:forall pre result,evaluate(before_mark YbX(Yh f0),h)=(result,pre) ->YaW result ->
rjbL h ev rec pre/\(Layout pre/\account_snapshot s pre bs tx) /\Yj pre ev 88=Yj s ev 88).
{ intros pre result E Fl.
destruct(YiZZ cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind
(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yer s h ev rec MG(proj1 Inv))Before After
(Yen s h ev MG Buf)Ah
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)
Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Yci s h pre bs tx
(YdZ s s h bs tx Eq(Yjj s bs tx))Snap))_));rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
}
refine(YiZY cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live(Q&Snap).
pose proof(eq_trans Data0(eq_sym Same))as Data.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(Yer pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:YoD en ev rec).
{ intros p Cell;apply(YOs s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaK en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Ypy s en ev rec _ _ Chain(proj1(YpO _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yo mid stop)by(change(Yo(Yl mid)stop);rewrite<-Fin;exact Ptr).
assert(Heap:Yle pre en).
{ destruct(evaluate_invariants _ _ _ _ E)as(D0&_&B0&_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
refine(conj(eq_sym(f_equal snd Data))(conj _(conj _ _))).
*rewrite D0,(proj2 Mh);exact(proj2(path_mapped _ _ _ _ Mh At)).
*rewrite B0;exact(reached_byte_order _ _ _ _ At).
*intros;now rewrite(f_equal fst Data:memory pre=memory en).
}
destruct Heap as(Glo&Dom&Byte&Low).
assert(Aen:Y8 en).
{ unfold Y8,YaL;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)).
}
destruct(Push pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live Log Cs Aen St(ex_intro _ stop(conj End(conj Al Max)))
(Yyp cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj Glo(conj Dom(conj Byte Low)))Q))as(Pin&Next).
exact(conj Pin(Yci s en mid bs tx(Yci s pre en bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre en Q Dom Byte Low))Next)).
Qed.
End TrackCache.
End QcXp.

Module QcXq.
Import Qdr Qux.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Q5h Q7r Qef Qb6 QPx Qar QxQ Qb8 QT Qb3 Qet QaJ QbY Qbr QaF Qf5 QbM QaC QaU Qrk QpW QaN QQ QbT QbP Qai Qcu Qao QJ Qcd Qac Qag Q69 QcXn QcXp QDv QhH QaI QN QG Qaz Qkl Qad QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YiZb input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(YeA op)h site x ->YN site f args ->
reached YA s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
Yb6 x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx) ->
(forall pre u en mid val,
evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbX target u(Yh f0)h) ->
Yy pre=Yy u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybn en ->YF en ev ->Yy en=Yy u ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YEh u en ->rjbL h ev rec pre ->YoD en ev rec ->YaK en ev rec tail ->
Y8 en ->Qb3.Yay en ev rec ->
(exists stop,Yo mid stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
Layout en ->Layout mid/\account_snapshot en mid bs tx) ->
(Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiZa cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena _ Push).
refine(YiZX cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- exact(YiYz cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Names Other;tauto)Sender At Here Reach Bx Old Enter Eval Good Lz).
Qed.
End TrackCache.
End QcXq.

Module QcXr.
Import QVt Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qxg Qb6 Qar QxQ Qb8 QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QAX Qf5 QaC QaU Quo Qrk Qsz QQ QbT Qab Q7W Qai Qaf Qao QJ Qcd Qac Qag QcXJ QcX1 Qni QhH Qaa QN QG Qam QPu QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiZc input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(YeA 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb6 x fin bs tx msg fence first/\
Ydp cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(YrZ a u e x fin YbX _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
assert(Keep:Yb6 inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YiYN X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)). }
destruct(YiXv input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)_ ws item items
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next&Post) &Snap).
split;[exact(YeL x inner fin _ _ _ _ _(Ya1 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Yci x inner fin bs tx
(YdZ x x inner bs tx eq_refl(Yjj x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QcXr.

Module QcXs.
Import QVt Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qhh Qxg QHK Qef Qb6 QPx Qar QxQ Qb8 QT Qnk Qb3 QaJ Qap QaF Qf5 QbM Qaj QaC QgL QaU Qrk Qsz QQ QsN QnT Qab Q0U Q7X QZs Qai Qao QJ Qcd Qac QoY QWg Q9W QhH Qnx Qaa QaI QN QG Qam QiE Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiZd input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
sender_site site=true ->YN site(strlit "get_account")args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb6 x z bs tx msg fence first/\
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YrZ a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5X op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
assert(Res:Yb6 x z bs tx msg fence first).
{ intros own R;exact(proj1(YiYO X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix
(or_introl(Ywd bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)). }
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).

destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YLp bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key/\ YeS en bs key \/
Ye2 en tx 8 20 key/\Ye2 en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:Yd5 en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left]. }
left;exact(YfZ en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(Yk3 en bs tx msg fence first key
(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))). }
destruct(YiTd input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items key rv ws item kb
D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post&Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Yci x en z bs tx(YdZ x x en bs tx eq_refl(Yjj x bs tx))
(Y7c input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QcXs.

Module QPN.
Import Qdr Qux.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q5h Q7r Qef Qar QxQ Qb8 QT Qb3 Qet QaJ QbY Qbr QaF Qf5 QbM QaC QaU Qrk QpW QaN QQ QbP Qab Q0U Qai Qcu QJ Qcd Qac Qag QcXq QcXr QcXs QDv QhH QaI QN QG Qaz Qkl Qad QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YiZe input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
(forall pre u en mid val,
evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbX target u(Yh f0)h) ->
Yy pre=Yy u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybn en ->YF en ev ->Yy en=Yy u ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YEh u en ->rjbL h ev rec pre ->YoD en ev rec ->YaK en ev rec tail ->
Y8 en ->Qb3.Yay en ev rec ->
(exists stop,Yo mid stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
Layout en ->Layout mid/\account_snapshot en mid bs tx) ->
(Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiZb cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _ Push).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Names as[->|[-> ->]].
- exact(YiZd cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Old).
- pose proof(YQM input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2)as Cbk.
exact(YiZc cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old).
Qed.
End TrackCache.
End QPN.

Module QcXt.
Import Qux Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qxg QNP QM1 Qef Qar Qka Qb8 QT Qet QaJ Qbh QbY QaF Qf5 QbM QaC QaU Qrk QQ QbT QbP Qab Qai Qcu QJ Qcd Qac QPN Qwn QDv QOO QhH Qaa QaI QmS QN QdF QG Qaz Qkl Qad Qbi QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YiZf input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA s(Yh(Yaz op))h ->
Yl h=Yl(Ya0 s(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall en mid,
reached YA s Ybn en ->lower<=clock mid ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
YX4 en en bs tx msg fence first ->YgzP en mid rec ->
(exists stop,Yo mid stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
Layout en ->Layout mid/\account_snapshot en mid bs tx) ->
(Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Journal Fields Push.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiZe cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros pre v en mid val Prefix(tgt&Path)Data Ret Reach Act Same0 Call End Args Live Between Cs Ga St Stop Len.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEL input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal Fields h Hit Eq pre Prefix Time)as(Tables&Log&Key).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YXM h pre v en ev f0 tgt bs tx msg fence first Kind(path_mapped _ _ _ _ Ms Hit)Fr Ev Path Data Args Key)
as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx msg fence first owns R _ _ _ _).
- rewrite D0;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybu en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:YX4 en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ Stop Len).
refine(YgzR en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Between _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End QcXt.

Module QcXu.
Import Qdr.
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
Import QFa QB2 QPp Qc1W QI0 QM1 Qb6 Qar QY QT QaJ Qap QaF Qaj QaU QQ Qab Qai QdG Qao QJ Qcd Qac Qag QRC QhH QoA Qaa QaR QN QdF QG Qkl.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YiZg sys input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA sys ->
reached YA sys Ybn en ->
Ya9 start ws ->Step p ->Y7 pre bs tx msg fence first X ->
Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybn en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YX4 pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Step t/\account_snapshot p t bs tx.
Proof.
intros D start U P Sys Main Layout Old Owners Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Ygk5 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp&R&K&Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(proj2(YhQT pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E
ltac:(rewrite Whole;exact Time)))as Rel.
exact(YiZL cacheTag buf ws X kb input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgK entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)site s args body ls rt
Reach Here Enter outcome t Run Good(proj1(Rel site s args body ls rt Reach Here Enter outcome t Run Good X Owners))).
Qed.
End Prologue.
End TrackCache.
End QcXu.

Module QcXv.
Import Qux Qdr.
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
Import QFa QNP QI0 QbfT QM1 QbfN Qar Qjt Qan QaJ QZ Qbh QaF Qaj QaC QbI QQ Qab Qai QJ QaV Qcd Qac Qag Qni QRA QcXu QRB QRw QhH Qvu Qqy Qaa QN QdF QG Qkl Qad.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YiZh sys input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA sys ->
reached YA sys Ybn en ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n ws ->
Ya9 start ws ->Step pre ->
Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YX4 pre en bs tx msg fence first ->YgzP en t rec ->
memaddrs t=memaddrs en ->be t=be en ->Step t/\account_snapshot pre t bs tx.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&
_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).

assert(Started:Step final/\account_snapshot entry final bs tx).
2:{ destruct Started as(Final&Snap).
assert(LowWord:forall q,w2n q+8<=scratchStart ->memory t q=memory final q).
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
split.
- exact(Yyp cacheTag final t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord)))Final).
- refine(Yci pre entry t bs tx _(Yci entry final t bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X final t Final
(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord))).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
refine(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre entry hp Prior Ptr0
(eq_trans Di Dom) (eq_trans Bi Byte)_).
intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YiZJ cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(Ygk7 pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(pinned_frame cacheTag entry p bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YKo cacheTag pre entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YiZg cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial(proj1 Prior)Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiZI cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Initial)Body Flow TimeP _
(YiZF cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit A Fr Low Front Before After))).
- change(YgM(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YZM input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
destruct(Frame site x args body ls rt Seen Here Enter v y Call Good)as(Pin&Snap).
exact(conj(conj(Move site x args body ls rt Seen Here Enter v y Call Good)Pin)Snap).
Qed.
End Prologue.
End TrackCache.
End QcXv.

Module QcXw.
Import QzY Qux Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quq Qxg QfJ Qef Qar QT Qet Qan QaJ QaX Qb4 QbY Qf5 QbM Qaj QO5 QQ QbP Qab QjZ Qkz Qai QJ Qgr Qac Qfy Qni QcXt QcXv Qie Qia QhH Qs6 QxL QaR QN QdF QG Qd8 Qad QnI Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiZi input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybm(Ya5(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yl y=Yl u ->Y7 y bs tx msg fence first owns ->
receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yad x ev ->Y8 a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
YcB bs tx msg fence first a ev ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_)
(_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Target Fields Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(Yy4 input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)
as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;destruct Op as[->| ->];[now left|right;now left]).
refine(YiVr cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiZf cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed
(Yen x a ev eq_refl Buf)Arena RM Lay Links W1 W2 Target Journal Fields _).
- intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yo(Yl t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
- intros en mid Reach Cut Body Index Name Keys Opening _ Old.
destruct(evaluate_invariants _ _ _ _ Body)as(Dt&_&Bt&_).
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiZh cacheTag en bs pl rows n bo arr tx log buf kb ws X msg fence first a input ctxt s0 k lower en mid rec
D U P Site Reach Before After(proj1 Work)Work Old eq_refl eq_refl eq_refl _
(N.le_trans _ _ _ Base(proj1 Lay))Index Name Keys Opening Dt Bt).
rewrite Body;exact Cut.
Qed.
End TrackCache.
End QcXw.

Module QtO.
Import QzY Qux Qdr Qjo.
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
Import Qe7 QnY BBCopy BBPc QkP QfY Qar QdC Qau Qet Qan QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qaj QcO QbB Qa4 QQ QaL QbP Qcm Qab Qai Qcz QaE Qcu QqG QJ Qac Qag QcVx Qjf Qiv Qe4 QcWH QcWJ QqW QlZ QcWM Qie Qia QcWN QcWS Qtx QcWu QcWv Qj1 QcWx QcVR Qaa QaI QaR QN QG Qat Qaz Qct.
Import QcXE Q0o Qpu Qto Quq Qkz QnI QjZ Qid Qrk Qmh Qef Qkt Qs6 QcXG Qsv QcQv QhH QcVX QkC QnZ Qkb QeN QcXa QcOP QcXm QcXw QjM Qd8.

Import Qk6 Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yrk start bs pl rows n bo arr tx log buf msg fence first.
Definition YiZj(Live:state 64 F->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->
YbS(dec_clock x)y j ->YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y.
Definition YiZk(Live:state 64 F->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbS(dec_clock x)y j ->YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->reached driver head YA a ->List.In(w2n op)Yfw ->YhP bs pl rows n bo arr tx log buf msg fence first y/\
Yq8 x y).
End Prefix.

Theorem YiZl input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yi4 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
YZk start(lower+1) ->
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower+1<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->Live y ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
~YeJ a op ->List.In(w2n op)Yfw ->List.In(w2n op)YnS ->
YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\
YiYJ a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start At U P Query Tables LaunchReady x y j Past On Run Next Low W Lx Ly Old Head pc u op a NC Pc Site Fetch Call EndClock No Writer Byte.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(End:Yl y=Yl u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Low;exact Low).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymq start x Yca(lower+1)M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At
(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query)))as(Selected&Cr&WarmHead&Launches&Quiet&Paid&Create).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&_).
refine(YiYK input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first
(fun z=>Live z/\Yhf start head bs pl rows n bo arr tx log buf msg fence first Live z)
(fun z=>Ynr bs tx msg fence first z/\YoI head bs msg z)
D Launches Quiet Paid Create x y j Past On Run Next ltac:(lia) (conj Lx Head)
(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))) (proj1(proj1 Head))W Old
pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ltac:(lia)_).
intros root stack ev rec tail l ws kb C N X Buf Res _ Fields Key stamp Bundle.
destruct(classic(w2n op=244 \/w2n op=250))as[IsQuiet|OtherLaunch].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
exact(proj1(YiZ2 stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsQuiet End(proj1(Tables y Ly))
(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
(proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key Bundle)). }
destruct(classic(w2n op=241 \/w2n op=242))as[IsPaid|OtherPaid].
{ pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Selected head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head))W pc u op AS NC N1 N2
(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch IsPaid ev rec(proj1 X)Fr Gap)
as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query(proj1(Tables x Lx))
(Yt8 head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YiZi stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsPaid End(proj1(Tables y Ly))
(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
(proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(YfT bs tx msg fence first x a ev eq_refl Target)_ Bundle)).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yen x a ev eq_refl Buf)Arena h pre AtH En Prefix Time))). }
assert(CreateByte:w2n op=240 \/w2n op=245)by(clear -Byte OtherLaunch OtherPaid;cbn[YnS List.In]in Byte;intuition congruence).
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YiDF input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next ltac:(lia)
(proj1(proj1 Head))W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch CreateByte Arena ev rec
(proj1 X)Fr Gap(Yen x a ev eq_refl Buf))as Ready.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query(proj1(Tables x Lx))
(Yt8 head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YiZV stamp input ctxt s0 k(lower+1)x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)CreateByte(proj1(Tables x Lx))
(proj2(proj2(proj2 Head))Past Lx a eq_refl)
(proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(YfT bs tx msg fence first x a ev eq_refl Target)Res _ Bundle)).
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(Yn _ _ _ _ _ _ Site Hit)Eq))).
Qed.

Theorem YiZm input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->lower<=high ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->w2n YG<=w2n bs ->
Yi4 head msg owns ->
(forall x,reached driver head Yca x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->high+1+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
YqB start(lower+1) ->YZk start(lower+1) ->
YiLN head(lower+1)bs tx msg fence first Live ->
YiZj start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YiZk start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Hist On ltac:(lia))as Head.
split;[exact(Rule x y j Past On Run Next Low W Lx Hist Ly Old Head Diff)|].
intros pc u op a NC Pc Site Fetch Call End No Here Writer.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
destruct(Yg6b _ head(dec_clock x)y Code Inside Run)
as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')Code Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(YA,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:high+1<=clock u)by(rewrite EndClock in Low;exact Low).
destruct(Pass x Past On ltac:(lia)Lx Hist a u op eq_refl Here Fetch No Writer Call ltac:(lia))as(Move&Copy).
destruct(classic(List.In(w2n op)YmX))as[IsLog|NotLog].
{ pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymq start x Yca(lower+1)M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&_&After&_).
destruct(YiWl input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D M Site IsLog Fetch eq_refl End ltac:(lia) (proj1(proj1 Head))Old Arena(Copy(or_intror IsLog))After Call Move)as(Ch&LogMotion).
exact(conj Ch LogMotion). }
destruct(classic(w2n op=85 \/w2n op=255))as[Write|OtherWrite].
{ pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_).
pose proof Old as(Full&Stack&Owned&Order&Store).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
assert(Entry:Yl a=Yl x)by reflexivity.
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yia start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yko x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Chain))as Storage.
assert(Buffer:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Entry).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&J&_).
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[I _];contradiction).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct Write as[IsStore|Destruct].
2:{ pose proof(proj1(proj2(proj2 Light)))as DestructSite.
pose proof(DestructSite head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch Destruct ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Destruct in Fetch.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&_).
pose proof Runtime as(hp&_&_&_&Ptr&_).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill))).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain(proj2(proj1 Head))Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query(proj1(Tables x Lx))
(Yt8 head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Chain Missing)). }
pose proof(proj2(Yia start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(YiYH input ctxt s0 k a u ev rec(lower+1)bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch Call ltac:(lia)Layout Child(YfT bs tx msg fence first x a ev Entry Target)
J Cells Before After Ca Nest Xa Ptr Buffer Res(Ysy x a bs tx msg fence first ev Entry Log)
(YEm x a Entry Order)(Yyo x a msg Entry Stack)
(YAN x a bs tx msg fence first Entry Owned)Move Storage)as((Xu&_&Obs) &Post&Motion).
exact(conj(YiRk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(YiTH x a u y Entry End Motion)). }
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Writes head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch IsStore ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsStore in Fetch.
destruct(YiXh input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Core Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage)as(Xu&Obs&Keep).
destruct(YiXg input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage
(YiWs a u root stack ev rec tail l Nest Xa Obs Keep))as(Post&Motion).
exact(conj(YiRk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(YiTH x a u y Entry End Motion)). }
destruct(classic(YiWz(w2n op)))as[Byte|OtherByte].
2:{ assert(NotStationary:~YiLO(w2n op)).
{ unfold YiWz,YiUw in OtherByte;unfold YiLO;cbn[List.In];intuition congruence. }
pose proof(YiLS _ Writer NotStationary NotLog(fun H=>OtherWrite(or_intror H)))as Byte.
destruct(YiZl input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns Live
D At U P Query Tables LaunchReady x y j Past On Run Next ltac:(lia)W Lx Ly Old Head pc u op NC Pc Site Fetch Call EndClock No Writer Byte)
as(Post&Motion&_);exact(conj Post Motion). }
pose proof(YiX3 input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first floor owns Live
D U P Bound Geo Front Query Journal Tables)as Step.
refine(YiWt start head x y a u(lower+1)bs pl rows n bo arr tx log buf msg fence first
(YiX1 start head bs pl rows n bo arr tx log buf msg fence first Live)YiWz op Step
Past On ltac:(lia)_ eq_refl End ltac:(lia)Site Fetch Call ltac:(lia)Move Copy Byte(proj1(proj1 Head))Old _).
- exact(conj(conj Lx(conj Head(proj2(proj2(proj2(proj2 Old))))))(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head)))))).
- intros root stack ev rec tail l Nest Chain X Buffer Res Storage Back.
destruct(classic(w2n op=71))as[Self|NotSelf].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Self in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&_&_&Links&_).
exact(YiWq input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Runtime Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
destruct(classic(w2n op=93))as[Is|Not].
2:{ destruct Byte as[[B93|B71]|[Acc|Load84]].
- contradiction.
- contradiction.
- destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&_&After&Warm&Core&_&J&_).
unfold w2w in Fetch.
exact(YiWG input ctxt s0 k(lower+1) (w2n op)a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l
D U P Site Acc(fun E=>Copy(or_introl E))Buffer Front Warm Core J After ltac:(lia)Fetch Call Move Nest X Res Storage Back).
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Load84 in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&After&Warm&_&Links&J&_).
exact(YiWi input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Warm Buffer J(proj1(proj2 Old)) (proj1(proj2(proj2 Old)))Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Is in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&_&_&Links&J&Cap).
refine(YiXm input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l
D M Site After Links Fetch Call Move Nest X Res Storage Back _).
intros z(regions0&basecache&lencache&Rtcache&Ocache&Highcache&Apartcache&Cellcache).
destruct(YaM _ _ _ Nest)as((Frcache&Gapcache&_) &_).
refine(transient_packet_observe input ctxt s0 k a u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first z D Site Fetch Call(proj1 X)Frcache Gapcache Runtime Before After J Cap _).
exists regions0,basecache,lencache;exact(conj Rtcache(conj Ocache(conj(or_intror(conj Highcache Apartcache))Cellcache))).
Qed.

Theorem YiZn input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->lower<=high ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->w2n YG<=w2n bs ->
Yi4 head msg owns ->
(forall x,reached driver head Yca x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->high+1+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
YqB start(lower+1) ->YZk start(lower+1) ->
YiLN head(lower+1)bs tx msg fence first Live ->
YiZj start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YiUS start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(YiZm input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns Live D At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(End&Other).
split;[exact(fun C=>proj1(End C))|]. intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
exact(proj1(Other pc u op NC Pc Site Fetch Call EndFrame No Here Writer)).
Qed.
End QtO.

Module QcXx.
Import QlB QcP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmw QfA Qyn QbR7 Qdg QgA Qh7 QnZ QZ Qc4 QaX Qbe Qap QfN QbY QaF QbB Qa4 QaL QbP Qzg Qai Qcg QJ Qie QyB QhH QN QG Qba Qi8 QoN QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition YiZo(s t:T)child top ev rec tail bs pl rows n bo arr tx log buf msg fence first:=
exists ws kb Y,
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y/\
(forall b len,YnQ s((child,top)::(ev,rec)::tail)b len ->Y b len) /\
(forall b len,YcI t ev b len ->Y b len).

Lemma YiZp(start s t:T)child top ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first:
YaK s child top((ev,rec)::tail) ->
nested_frames root stack((child,top)::(ev,rec)::tail) ->
Yuw start s ->Ya3 t ev rec ->Yeb s t ev rec ->
YiZo s t child top ev rec tail bs pl rows n bo arr tx log buf msg fence first ->
YhP bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros Current Nested Head(Et&Ct&_)Obs(ws&kb&Y&Bundle&Old&Parent).
destruct(proj2 Head _ _ _ Current)as((_&_& (_&All&_) &_) &_).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest&Eq);injection Eq as<- <- <-;exact Rest. }
assert(Full:Yyw s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Ypy s t ev rec _ _ C
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypg s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,YaK t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YF in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcI t p b len ->YcI s p b len).
{ intros p r I;destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1u s t ev p r High Fr Above(Full p r I)). }
intros e q rest Next.
destruct(Only _ _ _ Next)as(-> & -> & ->).
apply(YiLa t bs pl rows n bo arr tx log buf msg fence first _ ws kb Y(proj1(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb Y cacheTag t Bundle))).
intros p r[Pair|I]b len Item.
- injection Pair as<- <-;exact(Parent b len Item).
- apply Old;exists p,r;split;[right;now right|exact(Back p r I b len Item)].
Qed.

End TrackCache.
Import Parameters SourceSemantics.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiZq input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first(x y:T)j(Extra:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->YbR start x ->YbS(dec_clock x)y j ->
Yuw start x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
Extra/\ exists cacheTag ws0,YaC x ws0(fst cacheTag) /\ YiZo cacheTag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first) ->
YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\ Extra.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya3 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(More&tag&w&AtX&Post).
split;[exact(YiZp tag start x y child rec parent prev rest _ _ bs pl rows n bo arr tx log buf msg fence first C N Full St Obs Post)|].
split;[|exact More].
destruct Post as(ws1&kb&Y&Bundle&_).
pose proof(proj2(Y6r bs pl rows n bo arr tx log buf msg fence first ws1 kb Y tag y Bundle))as AtY.
intros hp ws item next Top0 Initial0 Final0.
destruct(live_cache_unique x w(fst tag)ws item AtX Initial0)as(_&Eq).
destruct(live_cache_unique y ws1(fst tag)ws next AtY Final0)as(_&Eq2).
subst item next;intros base len Min Size Bound Clear;exact Clear.
Qed.
End QcXx.

Module QcXy.
Import QY QZ.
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
Import Qb6 QPb QBM QayX Qk8 Qb8 QFZ QT QU Qun Qap QfN QQ Qrj QbDE QaE QwB QcQA QcQ3 Qkm QmS QaR QN Qaq Qat Qad QAs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Import ListNotations.


Import QhE QZ Qdr QcTe Qd5 QayZ QaI QaQ.

Lemma YiZr {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:
YF8 s bs tx msg fence first hp old fresh warm owns ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(_&_&_&BT&TF&FM&MF&FH&_&_&Bl&_&_&Group&_)D B Keep.
refine(Y25 s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r(old++fresh))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|].
intros b len a Seg Cell;apply Keep;do 3 right;exists r,b,len;auto.
Qed.

Lemma YiZs {F}(s t:state 64 F)child bs tx msg fence first bound account storage(owns:word 64->N->Prop):
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s bound child account storage ->Ybg s child msg ->
Y7 s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(YhR,s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Ch Fr Access Links Rt Bs Tx Msg Call.
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVp s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaN YI(Yh guestFn_rollback_child_access)en)as(k&Debit).

destruct(YfSY en last bs tx msg fence first owns child bound account storage ret k M Name Fr
(Yit s en bound child account storage eq_refl Access)Links
(YiS s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
Bs Tx Msg Body Debit)as(_&_&_&_&hp&o&f&Layout&Cold).
refine(Yci s en(set_locals(locals s)last)bs tx(YdZ s s en bs tx eq_refl(Yjj s bs tx))_).
exact(YiZr en(set_locals(locals s)last)bs tx msg fence first hp o f[account;storage]owns Layout D Byte Cold).
Qed.
End QcXy.

Module QcXz.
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
Import Qd5 QpL QOK QaR QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

 
Definition YiZt(owns:word 64->N->Prop) (h top b:word 64)len:=
owns b len \/ (w2n h<=w2n b/\24<=len/\w2n b+len<=w2n top).

Lemma YiZu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
Ygl s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Ygl t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first(YiZt owns h top).
Proof.
intros Grow(H&_&_&_&_&_&_&Room&_&_&O&R&W&Group&_)
(Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_)
(h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvr s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvr s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvr s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len[I|(Low&Size&End)].
- specialize(Bounds' b len I);lia.
- split;[lia|auto]. }
split;[|exact(proj2 Gt)];intros item I;split;[exact(proj1(proj1 Gt item I))|].
intros b len c k[Old|(Floor&_)]Seg.
- exact(proj2(proj1 Group' item I)b len c k Old Seg).
- right;pose proof(proj2(proj2(YIt s h item c k(proj1(proj1 Group item I))Seg)));lia.
Qed.
End QcXz.

Module QcY0.
Import QaA QcXy Qdr.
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
Import Qw3 Qbwp Qbam Q99 Qbal Qar QY Qa3 QU Qm0 QAZ QrX QnZ Qap QfN Qn5 QaC QkU Qd5 QQ QUL Qpu QcXz QpL QhH QeN Qbj QN Qaq Qb9g Qad QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi evaluate.
Import ListNotations.

Theorem YiZv {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yed s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycp s bs tx msg fence first[(parent,previous)] ->Yct s parent previous ->
YIA s parent bs pl rows n bo arr tx log builder msg fence first ->Yuu s parent fence ->
w2n log+YJ<=w2n tx ->
(forall b len,YcI s parent b len ->X b len) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
evaluate(Ydd,s)=(None,t) ->
account_snapshot s t bs tx/\exists hp top,Yo s hp/\Yo t top/\
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb(YiZt X hp top).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Parent
(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved&Pin)E.
assert(ItemAway:Yav(YcI s parent)item).
{ intros b len c k A Seg;exact(High b len(Parent b len A)c k Seg). }
assert(RowAway:forall q,List.In q L ->Yav(YcI s parent)q).
{ intros q I b len c k A Seg;exact(Saved q I b len c k(or_introl(Parent b len A))Seg). }
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgXj s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf8M s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbG k _(Ybx k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yav(YcI s parent)r ->
forall b len a,YZ r b len ->YB b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YB in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
pose proof(YqN s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK)as Post.
split.
{ refine(YiZr s t bs tx msg fence first hp old fresh warm
(YS bs pl rows n bo arr tx log builder fence first)Lay Dom Byte _).
intros a Case;apply LK;destruct Case as[C|[C|[C|(q&b&len&I&Seg&Cell)]]].
- now left.
- right;now left.
- right;right;now left.
- do 3 right;exists q,b,len;split;[apply in_or_app;auto|auto]. }
exists hp,top;refine(conj H(conj Pt(conj _ _))).
{ exact(YiZu s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm X(proj1 Span)Lay Post RT). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj _(conj _ _))))).
3:{ intros b len[I|(Low&_)]c k Seg;[exact(High b len I c k Seg)|].
destruct Cache as(h&H0&_&_&Base&C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
right;exact(N.le_trans _ _ _(proj2(proj2(YkU s hp ws item Base C0 c k(or_intror Seg))))Low). }
4:{ split;[|exact Pin]. intros q I b len c k[[Old|(Low&_)]|Region]Seg.
- exact(Saved q I b len c k(or_introl Old)Seg).
- pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first L q Ext I hp old fresh warm Lay))as R.
right;exact(N.le_trans _ _ _(proj2(proj2(YIt s hp q c k R Seg)))Low).
- exact(Saved q I b len c k(or_intror Region)Seg). }
{ apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia. }
2:{ refine(YgXk s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
+apply Early;unfold YB in B;lia.
+apply Early;unfold YB in T;lia.
+apply LK;right;right;now left.
+apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcA s hp _ _ _ _ Rep Base Wide b len S)))).
+apply Early;unfold YB in J;lia. }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yis s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YB in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(YkU s hp ws item Low C0 b len(or_intror Seg))))).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact Post.
Qed.

Theorem YiZw(s t:state 64 HostMemory.HostMemory)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yed s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycp s bs tx msg fence first[(parent,previous)] ->Yct s parent previous ->
YIA s parent bs pl rows n bo arr tx log builder msg fence first ->Yuu s parent fence ->
w2n log+YJ<=w2n tx ->
Yi1O s parent ->
(forall b len,YcI s parent b len ->X b len) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
evaluate(Ydd,s)=(None,t) ->
account_snapshot s t bs tx/\exists Y,Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y/\
(forall b len,X b len ->Y b len) /\
(forall b len,YcI t parent b len ->Y b len).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Big Parent Start Run.
destruct(YiZv s t child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X
M Fr Above Ch Ix Chain Pk Logs Floor After Parent Start Run)as(Snap&hp&top&Ptr&Stop&Next).
split;[exact Snap|].
exists(YiZt X hp top);split;[exact Next|split;[intros;now left|]].
pose proof(proj1 Start)as(h&_&_&_&H&Al&Max&_).
pose proof(Yc0 s hp h Ptr H)as Eq;subst h.
destruct(YhIi s t parent previous hp child M Fr Above(proj1(proj1 Ix))Ch Ptr Max Al Pk Run)
as(Extent&Del&l&Pre&Post&Vec).
intros b len[I|(v&cap&Slot&Data&Size&Small&Low& ->)].
- destruct(Del b len I)as[Old|New].
+left;apply Parent;now left.
+right;exact(conj New(Extent top Stop b len I)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec top Stop b cap Data Size Small)as[(D&C)|(AboveHp&End&_& [Min|One])].
+left;apply Parent;right;exists l,cap;auto 8.
+right;split;[exact AboveHp|split;[lia|exact End]].
+destruct Pk as(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_).
rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One).
Qed.
End TrackCache.
End QcY0.

Module QcY1.
Import Qdr.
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
Import QHg Qar QU Qm0 QnZ Qap QfN QbY Qn5 QaC QRG QQ Qpu QcXx QcY0 QcPy QHC QyB QhH QeN QN QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem YiZx(s u z:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb:
let builder:=BuilderKeyBuffer buf in
let X:=YnQ s((child,top)::(parent,prev)::rest)in
YaK s child top((parent,prev)::rest) ->
Yr5 s msg ->Yt6 s ->
YH parent ->w2n child+280<=w2n parent ->
Yct u parent prev ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ydd,u)=(None,z) ->
YiHU s u parent ->w2n log+YJ<=w2n tx ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot u z bs tx/\YiZo cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Full M Ch I Run Prefix After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YiHX s u parent Prefix)as(Back&Headers).
assert(Big:Yi1O u parent).
{ intros l data Slot Data One.
destruct(Headers l data 1 Slot Data One)as(Old&Base&Cap).
exact(proj1(proj1(proj2(Order child top _ C)))l data Old Base Cap). }
assert(Both:forall b len,YcI u parent b len ->X b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|
exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycp u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:YjH u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Low.
assert(A:YcI u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists X;auto]. }
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(Yg0l u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)
as(Logs&Base).
destruct(YiZw cacheTag u z child parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X
M Fr Gap Ch I Chain Full Logs Base After Big(fun b len A=>proj1(Both b len A))Seed Run)as(Snap&Post).
split;[exact Snap|exists ws,kb;exact Post].
Qed.

Lemma YiZy(s z t:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:
YiZo cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YiHU z t parent ->
(forall ws kb Y,Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb Y ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y) ->
YiZo cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(ws&kb&Y&Bundle&Old&New)Headers Pass.
exists ws,kb,Y;split;[now apply Pass|split;[exact Old|]].
intros b len A;exact(New b len(proj1(YiHX z t parent Headers)b len A)).
Qed.
End TrackCache.
End QcY1.

Module QcY2.
Import Qdr Qux.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ6 Qw3 QbMS Qar QPb QhB Qah Qap QfN QaC QQ Qcg Qac Qni QcQ5 QcY1 QcXx QcQ6 QcPy QhH QoA QmS QN QdB QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition storage_keys:=Yx5++[strlit "ws";strlit "journal_n";strlit "journal";strlit "journal_cap"].

Lemma YiZz(s t:S)stmt r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(stmt,s)=(r,t) ->
(forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Run Keys Low(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Tables:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k I;apply Keys;apply in_or_app;left;cbn in I|-*;tauto).
split.
{ refine(YiS s t _ _ _ _ _ _ RT D B _ Low).
intros k I;apply Keys;apply in_or_app;now left. }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply Low;lia.
- refine(YxQ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s t Tables _ D B Low Prefix).
apply Keys;apply in_or_app;right;now left.
- refine(Yfx1 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yse tx cacheTag)L Before After s t stmt r Rows Run Tables _ Low).
intros k I;apply Keys;apply in_or_app;right;now right.
Qed.

Lemma Yia0(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped z ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl y=Yl u) ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YiHu z y ev rec M Fr Lo Room St Exit)as(_&_&Kept&_).
destruct Exit as[Eq|(h&u&H&Run&Y)].
- exact(pinned_frame cacheTag z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Eq Seed).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
apply(pinned_frame cacheTag u y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Y).
refine(YiZz h u Yw5 None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Run _ _
(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)).
+intros k I;set(allow:=fun f=>bool_decide(f=strlit "frame_exception") ||bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yw5,h)(proj1 Mh)_ _ _ Run);
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];vm_compute;reflexivity.
+intros a End;rewrite<-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.

Lemma Yia1(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped z ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl y=Yl u) ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qdr.account_snapshot z y bs tx.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YiHu z y ev rec M Fr Lo Room St Exit)as(_&_&Kept&_).
destruct Exit as[Eq|(h&u&H&Run&Y)].
- exact(YdZ z z y bs tx Eq(Yjj z bs tx)).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YdZ z u y bs tx Y
(Yci z h u bs tx(YdZ z z h bs tx H(Yjj z bs tx))
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X h u
(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)D Byte _))).
intros a End;rewrite<-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.

Lemma Yia2(x z y:S)child top ev rec rest bs pl rows n bo arr tx log buf msg fence first:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped z ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl y=Yl u) ->
Yct z ev rec ->
YiZo cacheTag x z child top ev rec rest bs pl rows n bo arr tx log buf msg fence first ->
YiZo cacheTag x y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros B L M Fr Lo Room St Exit Full Resume.
refine(YiZy cacheTag x z y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first Resume _ _).
- destruct Resume as(ws&kb&Y& (Rt&_) &_).
destruct Rt as(hp&_&_&_&Ptr&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
pose proof(YiHv z y ev rec Fr Lo Room(YiHu z y ev rec M Fr Lo Room St Exit))as(_&_&Keep&_).
apply(YiHV z y ev rec Full).
intros a A;apply Keep.
destruct(YyB z ev rec hp a(YeK z ev rec Full)Fr Ptr A)as[H|H];[left;lia|now right].
- intros ws kb Y;exact(Yia0 z y ev rec _ _ _ _ _ _ _ _ _ _ _ _ ws kb Y B L M Fr Lo Room St Exit).
Qed.
End TrackCache.
End QcY2.

Module QcY3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QaI Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QkU QaC Qth Qb4H Qxs QaR Qbt Qb8D Qb8f QtN QayZ Qkj Qd5 Qbb Qbd Qa5 Qbj QaA.

 
Theorem Yia3 {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
Yrl x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YIr x y log ->
w2n bs+80<dimword 64/\
exists hp old,List.Forall2(YaR x bs)(block_rows++[YaF])old/\
Yb8(fun b len=>b=bs/\len=80)x y/\
forall q,List.In q old ->Ybe x hp q/\Yb8(YZ q)x y.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&
(hp&old&fresh&warm&Lay) &_&Ext&Cv)Pass.
pose proof Lay as(H&Al&Lim&BsTx&_&_&_&_&_&_&Bl&Bind&_&_&ND&Bounds).
destruct(Ext hp old fresh warm Lay)as(Group&Diff).
set(allrows:=inners++fresh).
destruct(Yf3v(fun _=>True)allrows)as(items&Unique&Sub&Cover).
assert(Journal:forall i tab,w2n i<w2n count ->Yj x(YgQ log i)0=Word tab ->
List.In tab(map Yx items)).
{ intros i tab Lt T;apply Cover;[exact I|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->
exists r,Yx r=tab/\List.In r allrows).
{ intros off Io S;destruct(YWa off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybl x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
assert(Inside:forall r,List.In r items ->List.In r(inners++(old++fresh)++warm)).
{ intros r Ir;destruct(Sub r Ir)as(J&_);apply in_app_or in J as[J|J];apply in_or_app;[now left|right].
apply in_or_app;left;apply in_or_app;now right. }
assert(Protect:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall r,List.In r items ->forall c k,YZ r c k ->YU b len c k) ->
forall a,YB b len a ->memory y a=memory x a).
{ intros b len Low Size End Away.
assert(Fit:forall h,Yo x h ->w2n b+len<=w2n h).
{ intros h P;unfold Yo in H,P;rewrite H in P;now injection P as<-. }
refine(proj2(Pass b len(fun _=>False)Low Size Fit _)).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj Unique(conj Journal _))))))).
- split.
+intros r Ir;destruct(proj1 Group r(Inside r Ir))as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*exact(Away r Ir c k Seg).
*apply(Apart log YJ c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(Inside r Ir)(Inside q Iq)).
- intros t Bad;contradiction. }
assert(Bs:YS bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;split;reflexivity).
split;[pose proof(w2n_lt tx);lia|].
exists hp,old;split;[exact Bl|split].
- intros b len a(-> & ->)C;destruct(Bounds bs 80 Bs)as(L&K&E).
exact(Protect bs 80 L K E(fun r Ir c k S=>proj2(proj1 Group r(Inside r Ir))bs 80 c k Bs S)a C).
- intros q Iq.
assert(J:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(Q:List.In q(inners++(old++fresh)++warm))by(apply in_or_app;now right).
pose proof(proj1(proj1 Group q Q))as Ready;split;[exact Ready|].
intros b len a Seg C;destruct Ready as(L&_&Wide&Live).
destruct(YcA x hp _ _ _ _ Live L Wide b len Seg)as(B&K&E).
refine(Protect b len B K E _ a C).
intros r Ir c k S;refine(proj2 Group r q(Inside r Ir)Q _ b len c k Seg S).
destruct(Sub r Ir)as(Ir0&_);apply in_app_or in Ir0 as[I0|I0];[exact(Diff r q I0 J)|].
rewrite<-List.app_assoc in ND;intros Eq.
apply(YeYp old _ q r ND Iq(in_or_app _ _ _(or_introl I0)));now symmetry.
Qed.

Import QcTe Qdr Qia QmT Qpk Qac QZ Qar QN.

Lemma Yia4 {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->YIr x ep log ->
evaluate(Ypc,ep)=(None,fin) ->Yl t=Yl fin ->
account_snapshot x t bs tx.
Proof.
intros(_&_&_&address&lo&prior&_&R&_)Epi Pass Root End.
destruct(Yia3 x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior R Pass)
as(Fit&hp&old&Rows&Block&Keep).
destruct(evaluate_invariants _ _ _ _ Epi)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Root)as(D1&_&B1&_).
refine(YdZ x fin t bs tx End _).
refine(Y25 x fin bs tx hp old(eq_trans D1 D)(eq_trans B1 B)Rows _ _).
- intros i Bound;unfold Yj;rewrite(YNS ep fin Root).
apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YB;rewrite Yq by lia;lia.
- intros q I;destruct(Keep q I)as(Q&Same);split;[exact Q|].
intros b len a Seg C;rewrite(YNS ep fin Root);exact(Same b len a Seg C).
Qed.
End QcY3.

Module QcY4.
Import QZ QcY3 QcTe Qdr.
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
Import alignment.

Import QaA Qgd Ql7 Qw3 Qbae Qar QY Qd1 Qah QdC QSD Qxs Qb4D QtN QaC QkU QQ Qac Qb9 Qni Qb8g QhH Qjh QaI QN Qaq Qm1 QaQ Qad Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi.

Lemma Yia5 {F}(x y:state 64 F):
mapped x ->witer journal_guard journal_body x y ->
be y=be x/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws").
Proof.
intros M Run;enough(mapped y/\be y=be x/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))by tauto.
induction Run as[|w wv r u Wi(Mw&Byte&Name)Guard Nz Tick B Rr];[auto|].
split;[exact(YQ _ _ _ _ B Mw)|split].
- destruct(evaluate_invariants _ _ _ _ B)as(_&_&E&_);exact(eq_trans E Byte).
- refine(eq_trans _ Name).
exact(Yap _ _(proj1 decoder_keeps_ws) (journal_body,dec_clock w)(proj1 Mw)ltac:(vm_compute;reflexivity)_ _ B).
Qed.

Theorem Yia6 {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
witer journal_guard journal_body x y ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run(Rx0&item&address&L& (Placed&C) &Gaps&Loc&High& (prior& (rn&State) &Floor) &Saved&Pin).
pose(builder:=BuilderKeyBuffer buf).
pose(lo:=Yse tx cacheTag).
pose proof Bounds as(Before&Aft&Bo&Arr&_).
assert(After:w2n log+YJ<=w2n tx)by lia.
pose proof State as(N&Cap&Dir&Hist&Rm&O&Ext0&Cv0).
pose proof Rm as(h0&os0&fs0&ws0&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds0).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id0& (_& (_&SlotO) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id0;exact SlotO. }
destruct(YKS x y bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))Run)
as(_&_& (_&_&Dom&Mono) &Preserve&Pass).
pose(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YEF x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:Yrl x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
split.
2:{ destruct(Yia3 x y bs pl rows n bo arr tx log address builder msg fence first prior Rx Pass)
as(Fit&heap&tabrows&Bl&Block&Keep).
refine(Y25 x y bs tx heap tabrows Dom(proj1(Yia5 x y M Run))Bl _ Keep).
intros i Bound;unfold Yj;apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YB;rewrite Yq by lia;lia. }
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Bounds0 _ _ Reg))as Low.
pose proof(YetO x y tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Reg Before After Rm O Ext0 Cv0 Run)as Ry.
destruct(YgXV y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/YnP ws item b len ->
(forall a,YB b len a ->memory y a=memory x a) /\
(forall top r,Yo y top ->Ybe y top r ->Yf1 prior(Yx r) ->
forall c k,YZ r c k ->YU b len c k)).
{ intros b len Choice.
refine(YgXX x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct Choice as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya7 x h top q r Q Ready A);subst q.
destruct Choice as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+exact(Saved r I b len c k(or_intror(or_intror S))Seg). }
assert(New:YaC y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(Yia5 x y M Run)as(Byte&Name).
refine(Yis x y hp stop ws item Cache Grow _ Dom Byte _).
+exact Name.
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split;[exact(Preserve X Rx0)|].
exists item,address,L';refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Rows _))))).
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YB,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YO2 y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- split;[|exact Pin]. intros r I b len c k Region Seg.
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
destruct Region as[Old|S].
+refine(proj2(YgXX x y bs pl rows n bo arr tx log address builder msg fence first prior X b len Rx Rx0 Old Pass _)
top r(proj1 Layout)Ready(Only r I)c k Seg).
intros h1 q Ptr Rq Registered d size Cell.
destruct(Cv _ Registered)as(other&J&Eq).
pose proof(proj1(Each other(in_or_app _ _ _(or_introl J))))as Qo.
assert(other=q)by exact(Ya7 x h h1 other q Qo Rq Eq);subst other.
exact(Saved q J b len d size(or_introl Old)Cell).
+exact(proj2(Replay b len(or_intror S))top r(proj1 Layout)Ready(Only r I)c k Seg).
Qed.

Theorem Yia7(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
(exists e w,Yl e=Yl x/\witer journal_guard journal_body e w/\Yl y=Yl w) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot x y bs tx.
Proof.
intros M Links Bounds(e&w&Fe&W&Fw)Seed.
pose proof Bounds as(B&L&A&T&_).
assert(After:w2n log+YJ<=w2n tx)by lia.
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(Yia6 e w bs pl rows n bo arr tx log buf msg fence first floor ws kb X
Me(Yce x e Fe Links)Bounds W
(pinned_frame cacheTag x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fe Seed))as(Pin&Snap).
exact(conj(pinned_frame cacheTag w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fw Pin)
(YdZ x w y bs tx Fw(Yci x e w bs tx
(YdZ x x e bs tx Fe(Yjj x bs tx))Snap))).
Qed.

Theorem Yia8(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
(exists e w,Yl e=Yl x/\witer journal_guard journal_body e w/\Yl y=Yl w) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Route Seed.
exact(proj1(Yia7 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Route Seed)).
Qed.

Theorem Yia9(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run Seed.
pose proof Bounds as(B&L&A&T&_).
assert(After:w2n log+YJ<=w2n tx)by lia.
destruct(Y9k x y(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- split;[|exact(YdZ x x y bs tx Fr(Yjj x bs tx))]. exact(pinned_frame cacheTag x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fr Seed).
- exact(Yia7 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X
M Links Bounds(ex_intro _ e(ex_intro _ w(conj Fe(conj W Fw))))Seed).
Qed.
Theorem YiaA(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Run Seed.
exact(proj1(Yia9 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Seed)).
Qed.
End TrackCache.
End QcY4.

Module QcY5.
Import QlB Qdr QhH.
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
Import Qgd QfA Qbwf Qdg QhB Qj6 Qd1 QdC QT7 QgA Qcx Qix Qdh QiN Qc4 QaX Qbe Qap QfN QbY QaF Qaj QcO QaC QaY QbB Qa4 QQ QaL QbP Qcm Qab Qai QaE Qcg QJ Qcd Qac Qni Qjf Qiv QcY2 QcY4 QcXx Qtd QtO Qie QyB QhH Qaa QN QG Qat Qba QoN Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YiaB(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
forall mid ep en result z,
reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached YV(dec_clock x)Qcx.finish_body en ->Yl en=Yl ep ->
mapped en ->evaluate(Qcx.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
forall ws kb,Ya9 start ws ->FLOOKUP(globals x)Yee=Some(ValWord kb) ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ x((child,rec)::(parent,prev)::rest)) ->
account_snapshot en z bs tx/\Yct z parent prev/\YiZo cacheTag x z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.

End TrackCache.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Definition YiaC(x y:T)bs pl rows n bo arr tx log buf msg fence first:=
account_snapshot x y bs tx/\exists ws kb X,Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\
forall tag,Ydp tag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists w k Y,Ydp tag y bs pl rows n bo arr tx log buf msg fence first w k Y.

Theorem YiaD input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor(x y:T)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->YbR start x ->YbS(dec_clock x)y j ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
Yaw x ->YbM bs tx log bo arr floor ->
(forall cacheTag,YiaB cacheTag start x y bs pl rows n bo arr tx log buf msg fence first) ->
YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\
YiaC x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Layout Release P Res HeadSite Pre On Run Next Low Bank Step Inv Links Geo Body.
refine(YiZq input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first x y j _
D Layout Release P Res HeadSite Pre On Run Next Low Bank Step(proj1 Inv)_).
intros child rec parent prev rest Chain Fr Gap St Obs.
pose proof(Yn _ _ _ _ _ _ HeadSite(Yck head x Pre))as Site.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Geo as(B&L&Bo&Arr&_).
assert(After:w2n log+YJ<=w2n tx)by lia.
destruct(YiRq input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D Site Chain ltac:(lia)Inv)as(ws&kb&Work&Key&OldSeed).
enough(Keep:forall tag,Ydp tag x bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ x((child,rec)::(parent,prev)::rest)) ->
account_snapshot x y bs tx/\YiZo tag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ split.
- destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag0&Pin0).
split;[exact(proj1(Keep tag0 Pin0))|].
exists ws,kb,(YnQ x((child,rec)::(parent,prev)::rest));split;[exact OldSeed|].
intros tag Pin;destruct(Keep tag Pin)as(_&w&k0&Y&New&_);exists w,k0,Y;exact New.
- destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag&Pin).
exists tag,ws;exact(conj(proj2(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb _ tag x Pin))(proj2(Keep tag Pin))). }
intros cacheTag Seed.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&RecX&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite RecX in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:YlM y)by(destruct(YeQ y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg9p(dec_clock x)y j(proj1 M)Run Act Step)
as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcx.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\
(Yl y=Yl z \/exists h u,Yl h=Yl z/\evaluate(Yw5,h)=(None,u) /\Yl y=Yl u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(proj1(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaM _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Mz:mapped z)by exact(YQ _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya3 u parent prev)by(change(Ya3(Yl u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhIS h u parent prev Mh Fr Room Su Catch))). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
pose proof(pinned_frame cacheTag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(Yia9 cacheTag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _
Mm(Yce x mid Mid Links)Geo Call S1)as(S2&PreSnap).
pose proof(pinned_frame cacheTag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
destruct(Body cacheTag child rec parent prev rest Chain Fr Gap ltac:(lia)Room St Obs mid ep en result z
At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws kb Work Key S3)as(Snap&Packet&Resume).
split.
{ destruct Resume as(w&k0&Y&Post&_).
refine(Yci x mid y bs tx(YdZ x x mid bs tx Mid(Yjj x bs tx))_).
refine(Yci mid en y bs tx(YdZ mid ep en bs tx End PreSnap)_).
exact(Yci en z y bs tx Snap
(Yia1 cacheTag z y parent prev bs pl rows n bo arr tx log buf msg fence first w k0 Y
B After Mz Fr ltac:(lia)Room St Exit Post)). }
exact(Yia2 cacheTag x z y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first
B After Mz Fr ltac:(lia)Room St Exit Packet Resume).
Qed.
End QcY5.

Module QcY6.
Import Qdr Qux.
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
Import Qgd Qbfv Q3a Qqp QT QU QN5 QdC Q7V QBF QUw Qxw Qap QaF Qpe QaC QkU QQ Qac Qb8g QcY4 QcQk QhH Qvu Qjh QN Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiaE(h u:T)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped h ->Yaw h ->YbM bs tx log bo arr floor ->
(exists e w,Yl e=Yl h/\witer journal_guard journal_body e w/\Yl u=Yl w) ->
Ydp cacheTag h bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yj4 h u.
Proof.
intros M Links Bounds(e&w&E&Run&W) (_&item&address&L&_&_&_&_& (prior& (rn&State) &_) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite E).
destruct(YKS e w bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce h e E Links)Bounds
(Y79 h e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))Run)
as(_&_&Prot&_).
exact(Yoy h e u(Ymx h e E)(Yoy e w u Prot(Ymx w u W))).
Qed.

Theorem YiaF(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yaw s ->YbM bs tx log bo arr floor ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl t=Yl last ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot s t bs tx.
Proof.
intros M Fr Act Empty Links Bounds Pre Run Caught Err Handler End Seed.
pose proof Bounds as(BL&Lo&Bo&Arr&_).
assert(LT:w2n log+YJ<=w2n tx)by lia.
destruct(Yglr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof Fee as(G&D0&Byte&_).
pose proof(Yyp cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT
(conj G(conj D0(conj Byte(Y74 _ _ _ Fr Fee))))Seed)as Sh.
destruct(YiJG s h child bs tx msg fence first X Fr Fee(proj1 Seed))as(_&_&Lh&_).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YK6 _ _ _ _ Handler)as(u&Restore&Tail).

pose proof(Ygls h u Mh Restore)as Path.
pose proof(YiaE h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as High.
destruct(Yia7 cacheTag h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as(Su&Snap).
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

destruct Change as(Gl&Dom&Order&Words).
split.
2:{ exact(Yci s h t bs tx
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s h Seed D0 Byte(Y74 _ _ _ Fr Fee))
(Yci h u t bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X u t Su Dom Order
(Y74 _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))). }
refine(Yyp cacheTag u t bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT _ Su).
exact(conj Gl(conj Dom(conj Order(Y74 _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))).
Qed.


End TrackCache.
End QcY6.

Module QcY7.
Import Qdr Qux.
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
Import lemmas.
Import Ql7 Qw3 Qb6 Qbz9 QDI Qar QY Qah QvX Qap QfN QaC QQ Qdv Qrj Qcg QcQa QcQ9 QcQ3 QcPy QhH Qy3 Qb4z QN Qaq QbbN Qad Qae QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Definition YiaG:=Eval vm_compute in call_closure 5000[] (map strlit["set_retdata";"stack_push";"address_to_u256"]).
Local Definition YiaH f:=existsb(fun g=>bool_decide(g=f))YiaG.

Lemma YiaI(s t:T)p r:
(p=YzQ \/p=Yt3 \/p=YIm) ->mapped s ->evaluate(p,s)=(r,t) ->
forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yap k YiaH _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.

Lemma YiaJ(s t:T)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yct s ev rec ->be t=be s ->
(forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YR8 s s t ev[] /\forall bs tx msg fence first,Yb6 s t bs tx msg fence first) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yct t ev rec/\YiHU s t ev/\
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s t bs tx.
Proof.
intros BL LT Full Byte Keys Effects Seed.
pose proof Seed as(Rt&item&address&L& (Placed&C) &Gaps&Loc&High&Rows&Saved).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
destruct(Effects hp H Lim)as(Keep& (Dom&Mono&Words&_) &Pass).
split;[exact(Ynl s t ev rec Full Dom Mono Words)|].
split;[exact(YiHV s t ev rec Full Words)|].
split;[|exact(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s t hp Seed H Dom Byte(fun a _=>Keep a))].
split;[exact(Pass bs tx msg fence first X Rt)|].
pose proof(Pass bs tx msg fence first X Rt)as(stop&_&_&_&Ptr&Align&Bound&_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(h&P&Grow&_).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
pose(builder:=BuilderKeyBuffer buf).
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- refine(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
pose proof Rt as(h0&_&_&_&H0&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-;intros;apply Keep;lia.
- refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))
(Pass bs tx msg fence first _(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first C))).
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yis s t hp stop ws item Cache Grow(Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Part W;apply Keep.
pose proof(YkU s hp ws item Base Cache b len Part);unfold YB in W;lia.
- refine(Yww s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)L Rows _ _ BL LT).
+constructor;[exact H|exact Ptr|exact Align|exact(conj Grow Bound)|apply Keys;right;now left|apply Keys;do 2 right;now left|exact Dom|exact Byte|exact Keep].
+intros k I;apply Keys;do 3 right;exact I.
Qed.

Lemma YiaK(s t:T)p ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(p=YzQ \/p=Yt3 \/p=YIm) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
Yj s ev 216=panSem.Word(n2w 0) ->
Yiq s ev ->YFC s ev rec ->Yct s ev rec ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yct t ev rec/\YiHU s t ev/\
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s t bs tx.
Proof.
intros BL LT Which M Fr Lo Room St Zero Fit Log Full Run Flow.
apply(YiaJ s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Full
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) (YiaI s t p r Which M Run)).
intros hp H Lim.
{ destruct Which as[->|[->| ->]].
- exact(YiI7 s s t YzQ ev rec[]r hp(or_introl eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full
ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(YiI7 s s t Yt3 ev rec[]r hp(or_intror eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full
ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(YiIx s s t ev rec[]r hp M Fr St H Lim Fit Log Full
ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow). }

Qed.
End TrackCache.
End QcY7.

Module QcY8.
Import QcXy Qdr Qux.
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
Import Ql7 Qw3 Qb6 Qbwy Qfn Qar Qk8 Qb8 QU Qap QaC QQ Qrj QaE QcY2 QcQB QhH QN Qaq Qat QAs QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem YiaL(x y:T)child bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped x ->Ya x(strlit "child")child ->YH child ->
YpF x child ->Ybg x child msg ->
evaluate(YhR,x)=(None,y) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot x y bs tx.
Proof.
intros BL LT M Ch Fr Ready Links Call Seed.
destruct Ready as[(A&B)|(bound&account&storage&Access&Le)].
{ destruct(YaN YI YhR x)as(k&Debit).
destruct(YeYj x y child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
split;[|exact(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y Seed D Byte(fun a _=>Mem a))].
exact(YiZz cacheTag x y YhR None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT Call
(fun q _=>Keys q)(fun a _=>Mem a)Seed). }
destruct Seed as(Rx&item&address&L& (Placed&C) &Gaps&Loc&High&Rows&Saved).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YEF x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose proof(Yid x bs tx msg fence first owns X Rt Rx)as Both.
assert(R:YpF x child)by(right;exists bound,account,storage;auto).
split.
2:{ exact(YiZs x y child bs tx msg fence first bound account storage _ M Ch Fr Access Links Both
(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))
ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call). }
destruct(YiIB x y child bs tx msg fence first _ M Ch Fr R Links Both
(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))
ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call)as(Post&Keep&_).
destruct(YhJ0 bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)kb BL LT
x y child bound account storage ws item L M Ch Fr Access Links Call C Rows)as(New&Final).
split;[exact(Yej y bs tx msg fence first X _ Post(fun b len A=>or_intror A))|].
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Final Saved))))).
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;right;right;right;right;right;split;reflexivity.
+pose proof(proj1 C)as(_&_&_&_&Base&_).
unfold YB;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Base;lia.
- exact(YO2 y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))
(Yej y bs tx msg fence first owns _ Post(fun b len A=>or_introl A))).
Qed.
End TrackCache.
End QcY8.

Module QcY9.
Import Qdr Qux.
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
Import Ql7 Qb6 Qar QPb Qk8 Qb8 QY QyU QU QBj QnZ Qap QfN QaC QQ Qrj QsJ QwB QcY2 QcQ7 QcQA QcY7 QcQB QcY8 QcPy QhH Qkm QN Q87 Qad QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiaM(s t:S)child ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
YZH s ev rec ->Yct s ev rec ->
Ya s(strlit "child")child ->YH child ->
YpF s child ->Ybg s child msg ->
evaluate(Yjx,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall b len,YcI s ev b len ->X b len) ->
account_snapshot s t bs tx/\Yct t ev rec/\Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall b len,YcI t ev b len ->X b len).
Proof.
intros BL LT M Fr Low Gap Ready Full Ch Child Rdy Links Run Flow Seed Cover.
pose proof Seed as(Rt&item&address&L& (_&C) &_).
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_).
change(w2n hp<=scratchStart)in Hi.
rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YEF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C)as Cache.
pose proof(Yid s bs tx msg fence first _ X Cache Rt)as Both.
destruct(YiIB s a child bs tx msg fence first _ M Ch Child Rdy Links Both
ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Roll)
as(_&Keep&High).
assert(H:forall i,i<=232 ->Yj a ev i=Yj s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:YZH a ev rec).
{ refine(YiI9 s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold Yz3 in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:YZH c ev rec).
{ refine(YiI9 a c ev rec Ra(fun k _=>Y67 a c None k(proj1 Ma)Account)
(YfTa a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YLr a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfTT;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yo a hp)by(unfold Yo;rewrite(YfTm YhR s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yo c hp)by(unfold Yo;rewrite(Y67 a c None _(proj1 Ma)Account);exact Pa).
assert(W:forall w,Yec s ev w ->memory a w=memory s w).
{ intros w Q;pose proof(YeK s ev rec Full)as Pair.
destruct(YyB s ev rec hp w Pair Fr Ptr Q)as[Prev|[Band|[->| ->]]].
- destruct(YJo s ev rec hp w Pair Fr Ptr Q Prev)as(base&len&Seg&Cell).
exact(Keep base len w(or_intror(Cover base len(or_introl Seg)))Cell).
- apply High;lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia. }
assert(Fa:Yct a ev rec).
{ refine(Ynl s a ev rec Full(proj1(evaluate_invariants _ _ _ _ Roll))_ W).
intros l(h&H0&V);exists h;rewrite(YfTm YhR s a None(proj1 M)(or_introl eq_refl)Roll);auto. }
pose proof(YiI1 a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiI3 s a c ev rec[]hp Fr Fa Pa Hi ltac:(intros p q I;inversion I)
(YiHz a c ev rec Tail))as(Dc&Gc&Wc&_).
pose proof(Ynl a c ev rec Fa Dc Gc Wc)as Fc.
destruct(YiaL cacheTag s a child bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT M Ch Child Rdy Links Roll Seed)as(Sa&Snap).
pose proof(YiZz cacheTag a c YnE None bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT Account(fun k _=>Y67 a c None k(proj1 Ma)Account)
(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A))Sa)as Sc.
destruct Rc as(St&Fit&Log&Zero).
destruct(YiaK cacheTag c t YzQ ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT(or_introl eq_refl) (YQ _ _ _ _ Account Ma)Fr Low Gap St Zero Fit Log Fc End Flow Sc)
as(Ft&Headers&Bundle&EndSnap).
split.
{ destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
exact(Yci s a t bs tx Snap
(Yci a c t bs tx
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X a c Sa D B
(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A)))EndSnap)). }
refine(conj Ft(conj Bundle _)).
intros base len Q;apply Cover.
apply(proj1(YiHX s a ev(YiHV s a ev rec Full W))).
apply(proj1(YiHX a c ev(YiHV a c ev rec Fa Wc))).
exact(proj1(YiHX c t ev Headers)base len Q).
Qed.
End TrackCache.
End QcY9.

Module QcYA.
Import Qdr.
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
Import QHg Qar Qk8 Qb8 QyU QU QBj QUs QvX Qm0 QnZ Qap QfN QbY Qn5 QaC QQ Qxx Qrj Qpu QcQA QcY9 QcY7 QcQb QcY1 QcXx QcPy QHC QyB QhH QeN QN QbbN QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem YiaN(s u t:T)p child top parent prev rest r bs pl rows n bo arr tx log buf msg fence first ws kb:
let builder:=BuilderKeyBuffer buf in
let X:=YnQ s((child,top)::(parent,prev)::rest)in
YaK s child top((parent,prev)::rest) ->
Yr5 s msg ->Yt6 s ->
YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YZH u parent prev ->Yct u parent prev ->
mapped u ->Ya u(strlit "child")child ->
((p=Yjx/\YH child/\YpF u child/\Ybg u child msg) \/
((p=Yk0 \/p=Yzi) /\
Yed u parent prev bs pl rows n bo arr tx log builder msg fence first)) ->
evaluate(p,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YiHU s u parent ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot u t bs tx/\Yct t parent prev/\YiZo cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Low Room Ready Full M Ch Cases Run Flow Prefix BL After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YiHX s u parent Prefix)as(Back&Headers).
assert(Both:forall b len,YcI u parent b len ->X b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|
exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycp u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros ev reg[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:YjH u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Under.
assert(A:YcI u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists X;auto]. }
destruct Cases as[(-> &Fc&Rdy&Links)|(Which&I)].
{ destruct(YiaM cacheTag u t child parent prev r bs pl rows n bo arr tx log buf msg fence first ws kb X
BL After M Fr Low Room Ready Full Ch Fc Rdy Links Run Flow Seed(fun b len A=>proj1(Both b len A)))
as(Snap&Ft&Post&Cover).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,X;auto]. }
assert(Arms:exists tail,p=Seq Ydd tail/\(tail=Yt3 \/tail=YIm)).
{ destruct Which as[->| ->];[exists Yt3|exists YIm];split;auto;reflexivity. }
destruct Arms as(tail& -> &Options).
destruct(Ypr Ydd tail _ _ _
ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto)
(proj1 M)Run Flow)as(z&Merge&Tail).
destruct(YiIy u z child parent prev bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain LogSpace Merge)as(_& (St&Fit&Log&Zero) &Fz&_).
destruct(YiZx cacheTag s u z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb
C Floor Order Fr Gap Full M Ch I Merge Prefix After Seed)as(Snap&ws1&kb1&Y&Post&Old&New).
destruct(YiaK cacheTag z t tail parent prev r bs pl rows n bo arr tx log buf msg fence first ws1 kb1 Y
BL After(or_intror Options) (YQ _ _ _ _ Merge M)Fr Low Room St Zero Fit Log Fz Tail Flow Post)
as(Ft&Keep&Final&EndSnap).
split;[exact(Yci u z t bs tx Snap EndSnap)|].
split;[exact Ft|exists ws1,kb1,Y;split;[exact Final|split;[exact Old|]]].
intros b len A;exact(New b len(proj1(YiHX z t parent Keep)b len A)).
Qed.
End TrackCache.
End QcYA.

Module QcYB.
Import Qdr.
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
Import Qb6 QPb Qah QUs Qpt Qap QfN QaC QQ Qxx Qdv Qrj Qac QcY7 QcQ3 QcXx QcQ6 QcPy Qb4z QN Qad QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Definition dispatch_names:=Eval vm_compute in call_closure 5000[] (Qdv.callees Yd4).
Local Definition YiaO f:=existsb(fun g=>bool_decide(g=f))dispatch_names.

Lemma YiaP(s t:T)p r:
(p=Yd4 \/p=Yjx \/p=Yk0 \/p=Yzi) ->
mapped s ->evaluate(p,s)=(r,t) ->
forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yap k YiaO _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->|[->| ->]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.

Theorem YiaQ(x s u v t:T)p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->Yl u=Yl s ->YH parent ->
evaluate(Yd4,s)=(r,t) ->
(p=Yjx \/p=Yk0 \/p=Yzi) ->
evaluate(p,u)=(o,v) ->pop_tail v t parent prev ->
Yct v parent prev ->
YiZo cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
account_snapshot v t bs tx/\Yct t parent prev/\
YiZo cacheTag x t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros BL LT M Eq Fr Run Which Arm Tail Full(ws&kb&Y&Bundle&Old&New).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Eq).
assert(Byte:be t=be v).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Arm)as(_&_&Bv&_).
rewrite Bt,Bv;exact(f_equal be(eq_sym Eq)). }
assert(Keys:forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals v)k).
{ intros k I;rewrite(YiaP s t _ _(or_introl eq_refl)M Run k I),
(YiaP u v _ _(or_intror Which)Mu Arm k I).
now rewrite(f_equal globals Eq:globals u=globals s). }
assert(Effects:forall hp,Yo v hp ->w2n hp<=scratchStart ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory v a) /\
YR8 v v t parent[] /\forall bs tx msg fence first,Yb6 v t bs tx msg fence first).
{ intros hp Ptr Hi;destruct Tail as(D&G&W&Pass).
split;[intros a A;apply W;left;lia|].
split;[refine(conj D(conj G(conj _ _)))|exact Pass].
- intros a Q;apply W;destruct(YyB v parent prev hp a(YeK v parent prev Full)Fr Ptr Q)as[A|A];[left;lia|now right].
- intros p0 q I;inversion I. }
destruct(YiaJ cacheTag v t parent prev bs pl rows n bo arr tx log buf msg fence first ws kb Y BL LT Full Byte Keys Effects Bundle)
as(Ft&Headers&Next&Snap).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,Y;split;[exact Next|split;[exact Old|]]].
intros b len A;exact(New b len(proj1(YiHX v t parent Headers)b len A)).
Qed.
End TrackCache.
End QcYB.

Module QcYC.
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
Import QaA Qgd Ql7 Qb6 Qfn Qbfp Qar QfN QaC QOb Qfv Qkz Qac QRv QcY7 QhH QaI QN Qaz QaQ Qad Qcp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiaR(en x:S)parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yct en parent prev ->
Yl x=Yl(Yfj en parent prev) ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT Full Eq Seed.
set(u:=Yfj en parent prev)in*.
refine(proj1(proj2(proj2(YiaJ cacheTag en x parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT Full(f_equal be Eq)_ _ Seed)))).
- intros k I;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,Yfj;cbn[set_global set_globals globals].
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros h H Lim.
assert(Same:memory x=memory en)by exact(f_equal memory Eq).
split;[intros;now rewrite Same|split].
+refine(conj(f_equal memaddrs Eq)(conj _(conj _ _))).
*intros low(hp&P&Bound);exists hp;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;now rewrite Same.
*intros;now rewrite Same.
+intros b t m f g;exact(YeL en u x b t m f g
(proj1(YglN en parent prev b t m f g))
(Ya1 u x b t m f g Eq)).
Qed.

Lemma YiaS(en x:S)parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yaw en ->w2n(YE bs)+59<=w2n tx ->
Yl x=Yl(Yfj en parent prev) ->
Yet x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_&item&addr&rows0& (_&C) &_)Links Gap Eq.
pose(builder:=BuilderKeyBuffer buf).
pose proof(YEF en ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(R:Yam en bs pl rows n bo arr tx log builder msg fence first)
by(exact(Yej en bs tx msg fence first _ _ Rt(fun b len A=>or_introl A))).
set(u:=Yfj en parent prev).
assert(U:Yaw u).
{ intros b t B T;unfold u,Yfj in B,T;cbn[set_global set_globals globals]in B,T;
rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yo en h ->Yo u h).
{ intros h H;unfold Yo,u,Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(YhG en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(YhG en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya1 u x bs tx msg fence first Eq O
(proj1(YglN en parent prev bs tx msg fence first)O R)). }
split.
- exact(YvE x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yce u x Eq U)Gap).
- split.
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End TrackCache.
End QcYC.

Module QcYD.
Import Qdr Qux.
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
Import Qbz9 Qk8 Qb8 QU QUs Qpt Qap QfN QbY QaF QaC QQ QOb Qxx Qrj QsJ Qac Qpu QcQY QcQA QcQX QcQC QcYA QcXx QcYB QcYC QcQ6 QcPy QHC QyB QhH Qy3 QN Qaz Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiaT(x en mid u:S)parent prev:
YiHU x en parent ->Yct en parent prev ->
(forall a,Yec en parent a ->memory mid a=memory en a) ->
Yl u=Yl(Yfj mid parent prev) ->
YiHU x u parent.
Proof.
intros(D&L&Tab&Vec)Full W Eq.
assert(Same:memory u=memory mid)by exact(f_equal memory Eq).
destruct(YiHV en u parent prev Full ltac:(intros;rewrite Same;auto))as(D1&L1&Tab1&Vec1).
split;[now rewrite D1|split;[now rewrite L1|split]].
- intros t Slot i Bound;rewrite(Tab1 t Slot i Bound);apply Tab;[now rewrite<-D1|exact Bound].
- intros t Slot i Bound;rewrite(Vec1 t Slot i Bound);apply Vec;[now rewrite<-L1|exact Bound].
Qed.

Theorem YiaU(x en mid s u v last:S)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb empty p o r:
let X:=YnQ x((child,top)::(parent,prev)::rest)in
YaK x child top((parent,prev)::rest) ->Yr5 x msg ->Yt6 x ->
mapped s ->YH child ->YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl u=Yl s ->Ya u(strlit "child")child ->
YiIr en parent ->Yiq en parent ->YFC en parent prev ->
Y5N en parent prev rest bs tx msg fence first ->YiIE en bs tx msg fence first ->
YiHU x en parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->
Yl u=Yl(Yfj mid parent prev) ->
((p=Yjx/\YpF mid child/\Ybg mid child msg) \/
((p=Yk0 \/p=Yzi) /\Yaw mid)) ->
evaluate(Yd4,s)=(r,last) ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
pop_tail v last parent prev ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot mid last bs tx/\Yct last parent prev/\YiZo cacheTag x last child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C Floor Order M Fc Fr Gap Low Room Ev Cur E Eq Ch Out Fit0 Log0 Resources Roots Prefix Effect Sw Arms Dispatch Run Flow Tail BL LT Addr Seed.
assert(G:globals u=globals s)by exact(f_equal globals Eq).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Eq).
destruct(YiIu en mid u child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero&_).
assert(Ready:YZH u parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YF in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YF;now rewrite G. }
pose proof Effect as(_& (Full0& (D&Grow&W&_) &_) &_).
pose proof(Ynl en mid parent prev Full0 D Grow W)as FullMid.
pose proof(YiaR cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT FullMid Sw Seed)as SeedU.
assert(Which:p=Yjx \/p=Yk0 \/p=Yzi)by tauto.
assert(Body:account_snapshot u v bs tx/\Yct v parent prev/\YiZo cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ refine(YiaN cacheTag x u v p child top parent prev rest o bs pl rows n bo arr tx log buf msg fence first ws kb
C Floor Order Fr Gap Low Room Ready Full Mu Ch _ Run Flow(YiaT x en mid u parent prev Prefix Full0 W Sw)BL LT SeedU).
destruct Arms as[(Bad&R&L)|(Good&Success)].
- left;exact(conj Bad(conj Fc(conj(Y8a mid u child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)
(Ynu mid u child msg(f_equal memory Sw)L)))).
- right;exact(conj Good(conj(proj1 Ready)(YiaS cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X Seed Success Addr Sw))). }
destruct Body as(Snap&Fv&Bv).
destruct(YiaQ cacheTag x s u v last p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first
BL LT M Eq Fr Dispatch Which Run Tail Fv Bv)as(EndSnap&Post).
split;[|exact Post].
refine(Yci mid u last bs tx _
(Yci u v last bs tx Snap EndSnap)).
exact(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X mid u Seed
(f_equal memaddrs Sw)(f_equal be Sw)(fun a _=>f_equal(fun m=>m a)(f_equal memory Sw:memory u=memory mid))).
Qed.
End TrackCache.
End QcYD.

Module QcYE.
Import Qdr.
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
Import Qyn Qbz9 Qk8 Qb8 QY QU QUs QjB Qcx QnZ QcZ Qap QfN QbY QaC QQ QOb Qxx Qrj Qab Qac Qni Qpu QcQj QcQR QcQU QcQY QcQh QcQX QcQi QcQC QcYD QcXx QcQd QcPy QHC QyB QhH Qy3 Qkm QN QRa Qa2 Qaz Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiaV(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
let X:=YnQ base((child,rec)::(parent,prev)::rest)in
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YiQ en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
forall ws kb,Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.

Lemma YiaW(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws kb:
let X:=YnQ base((child,rec)::(parent,prev)::rest)in
YaK base child rec((parent,prev)::rest) ->
Yr5 base msg ->Yt6 base ->YiHU base en parent ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
Yaw en ->Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
mapped en ->YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
YH child ->w2n child+280<=w2n parent ->YiIr en parent ->YiIq en child parent ->
Yiq en parent ->YFC en parent prev ->Yct en parent prev ->
Y5N en parent prev rest bs tx msg fence first ->YiIE en bs tx msg fence first ->
Ybg en child msg ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
YH p/\w2n child+280<=w2n r/\Yct en p r) ->
(forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->evaluate(Ycr,sn)=(None,mid) ->YpF mid child) ->
YiJB en parent prev rec ->
YiJE en z child rec parent prev rest bs tx msg fence first ->
YiaV base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
account_snapshot en z bs tx/\Yct z parent prev/\YiZo cacheTag base z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C0 Floor Order Prefix BL LT Addr Links Seed M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Pack Restore Output Sites Deposit.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,YiQ en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiJ4 en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)
as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=Yjx \/p=Yk0) ->
evaluate(p,s)=(None,v) ->YwQ v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJD en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size
Which Done(YiIt en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJA en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)
Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=Yjx \/p=Yk0 \/p=Yzi)by tauto.
assert(Middle:exists mid ws1 kb1,Yl x=Yl(Yfj mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first/\
((p=Yjx/\YpF mid child/\Ybg mid child msg) \/
((p=Yk0 \/p=Yzi) /\Yaw mid)) /\
Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx).
{ destruct Switch as[(_&F&_)|(Two&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)].
- exists en,ws,kb;split;[exact(eq_trans Eq F)|split].
+split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full|split].
*split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
*split;[intros Q Qr;exists Q;split;[exact Qr|intros;assumption]|intros;assumption].
+split;[|exact(conj Seed(Yjj en bs tx))].
destruct Which as[Bad|Good];[left;exact(conj Bad(conj(proj1 Support)Child0))|right;auto].
- subst kind.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(_& (High&Pass&Park) &Fail&Success).
destruct(Deposit result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved ws kb Seed)
as(ws1&kb1&New).
destruct(YiIn en sn mid M F Pre)as(Dom&Grow).
exists mid,ws1,kb1;split;[exact(eq_trans Eq Sw)|split].
+exact(conj High(YiIj en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park)).
+split;[|exact New].
assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid)).
destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)].
*left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]].
*right;split;[now right|apply Success;now rewrite<-E160].
*exact(False_rect _(Ne eq_refl)). }
destruct Middle as(mid&ws1&kb1&Sw&Effect&Arms&New&Snap).
destruct(YiaU cacheTag base en mid s x v last child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ws1 kb1 empty p o(Some result)
C0 Floor Order(path_mapped _ _ _ _ M At)Fc Fr Above Low Gap Ev Cur E Eq C ParentOut Fit Log Resources Roots Prefix Effect Sw Arms Call Body Out Tail BL LT Addr New)
as(More&Packet&a&b&Y&Bundle&Old&Covers).
split;[exact(YdZ en last z bs tx(eq_sym End)(Yci en mid last bs tx Snap More))|].
split.
- exact(Ynl last z parent prev Packet(f_equal memaddrs(eq_sym End))
ltac:(intros l;rewrite(f_equal globals End:globals last=globals z);trivial)
ltac:(intros;rewrite(f_equal memory End:memory last=memory z);reflexivity)).
- exists a,b,Y;split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym End)Bundle)|].
split;[exact Old|].
intros q len Part;apply Covers;unfold QnZ.YcI,Yev,Yj in*.
rewrite(f_equal memory End:memory last=memory z);exact Part.
Qed.
End TrackCache.
End QcYE.

Module QcYF.
Import Qdr.
Import SourceSemantics Parameters.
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
Import QbWX Qbfw Qbfx QY QU QdC QjB Qcx QcZ Qap QbY QQ Qac QcY6 QcY4 QcYE QyB QhH QN Qa2 Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiaX(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
let X:=YnQ base((child,rec)::(parent,prev)::rest)in
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YiQ en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
returned_deposit en en mid child message ->
forall ws kb,Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.

Theorem YiaY base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->YH child ->Yaw en ->YbM bs tx log bo arr floor ->
YiaX base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YiaV cacheTag base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Fc Links Bounds Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved ws kb Seed.
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ exists ws,kb.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YgOe sn mid child Ms K C Err Pre)as(e&w&E&W&End).
exact(Yia7 cacheTag en mid bs pl rows n bo arr tx log buf msg fence first floor ws kb _ M Links Bounds
(ex_intro _ e(ex_intro _ w(conj(eq_trans E Eq)(conj W End))))Seed). }
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(Ygm0 Qcx.finish_body en sn mid child message(Yac _ _ _ _ Path)
(proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
exact(Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved Ret ws kb Seed).
- exists ws,kb.
exact(YiaF cacheTag en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb _
M Fc(proj1 Chain)Empty Links Bounds F Body Caught Err Handler End Seed).
Qed.
End TrackCache.
End QcYF.

Module QcYG.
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
Import QaA Qid QkN Qyn Qhh QbrX Qbz9 QbzA Qdg Qar QY Qd1 QdC QT7 QgA Qfb Qcx Qix QSD Qan Qdh QZ QaX Qap QfN QbY QaF QaU QkU QaY QQ QbP Qzg QwB Qcg QJ Qcd Qac Qkt Qpu QlZ Qwx QcYF QcQR QcQl QcQt QcQX Qwu Q5n QcQi QcQC QcUv QcQq Q7h QcYE QcY5 QcPy QHC QyB QhH Qy3 QN QG Qba Qaz QuA QoN Qct Qae QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YiaZ(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
forall mid ep en result z,
reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached YV(dec_clock x)Qcx.finish_body en ->Yl en=Yl ep ->
mapped en ->evaluate(Qcx.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
forall ws kb,Ya9 start ws ->FLOOKUP(globals x)Yee=Some(ValWord kb) ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ x((child,rec)::(parent,prev)::rest)) ->
reached QG.entry_call start Qcx.finish_body en ->
YH child ->Yaw en ->Ybt en log ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
forall message key,Yj en message 32=panSem.Word key ->
w2n child+280<=w2n(message+n2w 32)%w ->Ycb en bs tx msg fence first key ->
YiTX cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb
(YnQ x((child,rec)::(parent,prev)::rest)).

Theorem Yiaa(start x y:T)bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->
Ybt x log ->mapped x ->YbR start x ->Yuw start x ->
YrT x bs tx msg fence first ->Yr5 x msg ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->
w2n(YE bs)+59<=w2n tx ->Yaw x ->
YbM bs tx log bo arr floor ->
Yt6 x ->
Ynr bs tx msg fence first x ->
YiJb x y bs pl rows n bo arr tx log buf msg fence first ->
YiIb start(clock y) ->YiIX start ->YiJV x ->YiJW start x y ->
YiaZ start x y bs pl rows n bo arr tx log buf msg fence first ->
YiaB cacheTag start x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Order Keys Sites Get Clear Saved Support Deposit
child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed.
assert(Before:Yct x parent prev).
{ destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
exact(Packets parent prev(or_introl eq_refl)). }
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ylv _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJI start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YF in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y5N en parent prev rest bs tx msg fence first).
{ refine(YiIF x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiIE en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Ynl x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfG1 start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcNK x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yz)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:Yiq en parent).
{ unfold Yiq,Ybi in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YFC en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhMS x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh8K start x en child rec _ Bank Chain(YcD _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Parent:memory x rec=panSem.Word parent/\Yj x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
assert(Finish:Yaf(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiIb start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiIs start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJC start x en child rec parent prev rest Bank Chain
(Saved parent rec B Parent)(YcD _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi09 bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcD _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaM _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply(proj1 High);change(w2n Yz)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yq by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Yb9 x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite(proj1 High);[exact Cell|change(w2n Yz)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
YQN en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi1h x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(Y9k mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiJH e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yl en=Yl x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiJQ en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
pose proof Geo as(BL&LT&BA&AT&_).
refine(YiaW cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws0 kb0
Chain Floor Order(YiHV x en parent prev Before W0)BL ltac:(lia)Addr LinksEn Seed Me Ce WordEn Fr PrevLow
Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0)
(YiIk x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)
Restore Output
(YiJR start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(Ymb YV(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)
Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths)
(YiaY cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me Fc LinksEn Geo _)).
intros rv message empty0 Flow0 Run0 Chain0 Empty0 Link sn done Path Eq K Ch0 Msg0 Pre Saved0 Ret ws1 kb1 Unused.
destruct(EntryKey(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))as(key&Slot&AboveKey&Held).
exact(YiTY cacheTag en done child message bs pl rows n bo arr tx log buf msg fence first ws0 kb0 _
BL ltac:(lia)Me(proj1 Chain0)Fc LinksEn Ret Seed
(Deposit child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed HitEn Fc LinksEn
(Ymb YV(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)
Cursor message key Slot AboveKey Held)).
Qed.
End TrackCache.
End QcYG.

Module QcYH.
Import QlB QcQr.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA QdC Qau Qc4 QaX Qbe Qaj QcO QbB Qa4 QQ QaL Qcm Qab Qai QaE QJ Qac Qu6 Qjf Qiv Qwx Qwu Q7h QcY5 QcYG Qtd QtO Qie QcKv Qaa QN QG Qat Qaz QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition Yiab(start head:T) (lower:N) (bs pl rows n bo arr tx log buf msg fence first:word 64) (Live:T->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->
YbS(dec_clock x)y j ->YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\
YiaC x y bs pl rows n bo arr tx log buf msg fence first.

Theorem Yiac input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->cut<=high ->
YbM bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
high+1<=clock y ->source_work YI YV(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yl y<>Yl x ->YbS(dec_clock x)y j ->
(forall cacheTag,YiaZ cacheTag start x y bs pl rows n bo arr tx log buf msg fence first)) ->
Yiab start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr Deposit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
assert(Low:cut+1<=clock y)by lia.
pose proof Head as((Bx&Keys) &_&_&Journal).
destruct(Journal Pre Lx x eq_refl)as(_&Sponge&BL&LT&Warm&Links0&Links&Names).
refine(YiaD input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Inv Links Geo _).
pose proof Inv as(Full&Floor&Own&Order&_).
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJT input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
pose proof(Yn _ _ _ _ _ _ H(Yck head x Pre))as HitX.
intro cacheTag.
refine(Yiaa cacheTag start x y bs pl rows n bo arr tx log buf msg fence first floor
M Base Sponge Names(path_mapped _ _ _ _ M HitX)Bx Full Own Floor Warm Addr Links Geo Order Keys _
(YiIc input ctxt s0 k(cut+1) (clock y)D U P Low)
(YiIY input ctxt s0 k D)Saved Support(Deposit x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag)).
intros child rec parent prev rest Chain Fr Gap St Obs Before count Name Pos.
destruct(YiRq input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D HitX Chain ltac:(lia)Inv)as(ws&kb&_&_&_&item&address&L&_&_&_&_&Rows&Sep).
refine(Yi2f x _ bs pl rows n bo arr tx log buf address msg fence first(w2n tx)L Rows _).
intros r I b len c size(p&q&J&Seg)Part.
apply(Sep r I b len c size);[left;exists p,q;split;[now right|now left]|exact Part].
Qed.
End QcYH.

Module QcYI.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qj0 QcE Qan.
Local Definition Yiad(p:prog 64):bool:=match p with
|DecCall k _ f _(Seq(panLang.Call _ name _) (DecCall eq _ cmp _ _))=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256" /\eq=strlit "eq" /\cmp=strlit "memeq")
|_=>false end.
Definition before_deposit:=outside_names(map strlit["create_finish";"depth0_prepare";"execute_block";"finish_child";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_code";"set_delegation"]).
Example deposit_after_init_checked:
forallb(cut_entry Yd3 Yiad before_deposit)(functions guestAst)=true/\
Ye7 Yd3 Yiad before_deposit QG.entry_call=true/\
Ye7 Yd3 Yiad before_deposit(Yh guestFn_set_code)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yiae input ctxt s0 k root sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ye7 Yd3 Yiad before_deposit root=false ->
reached QG.entry_call start root sys ->
reached root sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaH=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start Bad Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed&Safe&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycww input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
destruct(YcTC input ctxt s0 k st D Visit)as(hp&H&Hi&owner&tab&B' &Slot&Floor&_);rewrite B in B';injection B' as<-.
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.



Theorem Yiaf input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)sys ->
reached(Yh guestFn_set_code)sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaH=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start;exact(Yiae input ctxt s0 k _ sys p u D(proj2(proj2 deposit_after_init_checked))).
Qed.
End QcYI.

Module QcYJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEh QeE QT Qah QaT Qa9 Qca Qbk Qc8 Qaf Qs5 QJ Qaa QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate.

Import QbKf QcYI.
Theorem Yiag input ctxt s0 k en p u bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)en ->reached(Yh guestFn_set_code)en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good Bad Root)as(q&st&Q&At&Path).
pose proof(Yc5 Yd3 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Path Local)as Full.
destruct(YCd input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j&Lo&Hi&J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YP _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable&JK) &_).
rewrite(proj2(Yak _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QcYJ.

Module QcYK.
Import QVt QcXB Qdr QJk.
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
Import ListNotations.
Import Qhh QbkG QDX Qw3 Qef QZF QEl Qar QT QCB QU QdC QaC QQ Qa8 Qab QJ QRv QcQH QhH QaI QN Qaq QdF QG Qaz Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yiah(boot u last:S)bs pl rows n bo arr tx log buf msg fence first ca v ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped boot ->reached QG.entry_call boot(Yh guestFn_modify_state_commit)u ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yam u bs pl rows n bo arr tx log builder msg fence first ->
Yaw u ->Ybt u log ->
FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
Ya u(strlit "addr")ca ->Ycb u bs tx msg fence first ca ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) ->
Y1D bs tx msg fence first u last ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot u last bs tx.
Proof.
intros builder Map Path Order High After R Links(Ju&Cap)Buf A Created Body(_&_&Move&_)Bu.
pose proof(YvE u bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(F&Fields&_).
assert(New:Ybu u bs pl rows n bo arr tx log builder msg fence first)
by(exact(conj R(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Ycv bs tx msg fence first u ca)by(now right).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).

assert(Gap:YtM log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk2 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiY9 bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)boot u last v ca inner ws item kb
Map Path Base Span Gap Order High After New Buf Rows Cache A(YKX _ _ _ _ _ _ _ Ku)Body)as(Snap&Rend&Cend).
split;[split;[exact(Move sel RT)|]|exact Snap].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhb u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(ReadTx:Yow tx ca \/Ycb u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
destruct New as(Rm&Idx&Floors&All).
destruct(YgzJ u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Map Path)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_&_&_&_&_&_&Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcYK.

Module QcYL.
Import QcVj Qb2w QaR QaW Qae.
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
Import QaA QbaW Qar QY QT QU QrP QZ QaC QQ Qab QJ QcTe QcUy Qdr QbL0 QiX Qbj QaI QN Qaq QG Qaz QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yiai {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDf(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V
(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YU4 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 48=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Yci s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdZ en fin t bs tx Ft _).
refine(YiTh en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 48 32 32 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.

Import QVt QcXB Qdr QJk.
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
Import QaA Qb2 QDX QbiP QbiX Qw3 QVS QEl Qar QY QT QU QdC QaC QQ Qab QJ QcQQ QcQH QhH QaI QaxV QaR QN Qaq QG QaQ Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.

Lemma Yiaj(start origin s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first tab key value ret ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start(Yh guestFn_jset)s ->
Yam origin bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->YgrG origin s bs tx msg fence first key ->
(forall a,Ycy key 32 a ->YB key 32 a) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybt s log ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Y1D bs tx msg fence first s t/\Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot s t bs tx.
Proof.
intros builder M At Orig Links Hash Q Before After Names Slot T K V Run
(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
pose proof(YiIg origin s t bs pl rows n bo arr tx log builder msg fence first tab key value ret
(path_mapped _ _ _ _ M At)Orig Links Hash Q Before After Names Slot T K V Run)as E.
split;[exact E|].
split;[split;[exact(proj1(proj2(proj2 E))X RT)|]|].
2:{ pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
exact(Yiai s t bs pl rows n bo arr tx log builder msg fence first tab key value ret
(path_mapped _ _ _ _ M At)R Before After(proj1 Names) (proj2 Names)Slot T K V Run). }
assert(Gap:YtM log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk2 s ws bs item(proj1 Cache)Placed)as(Base&Span).

pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_&Tx&_).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
destruct(YDw _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Bound.
destruct(Ygu3 start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)inner ws item kb
M Before ltac:(lia)After T K V ltac:(cbn;tauto) (conj Dom Slot)Rows Base Span Cache Gap At Run ltac:(lia))as(Rend&Cend&Keep).
{ intros hp r H A Tr;right.
pose proof(YgrX s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
exact(proj2(Yf2n s tab key hp r(Yf2o s tab key K0)H A(proj1 Tr))). }
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a Low High;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- lia.
Qed.
End TrackCache.
End QcYL.

Module QcYM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import QT Qah QaT Qa9 QlK QcYI Qbk QdE QcB Qaf QJ Qaa Qjb QN QG Qh8.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Theorem Yiak input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)sys ->
reached(Yh guestFn_set_code)sys p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct deposit_after_init_checked as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _
(YP _ _ C _ _ Visit)Stable Route)).
exact(Y20 input ctxt s0 k st D Visit).
Qed.
End QcYM.

Module QcYN.
Import QVt QcXB Qdr QJk.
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
Import Qhh Qar QT QU Qan Qaj QaC QQ Qai QJ Qcd QWg QRv Qwu QcYM QcQH QhH Qaa QaI QN QG Qaz Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.

Lemma Yial input ctxt s0 k lower sys en t target rv bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let root:=Yh guestFn_set_code in
reached QG.entry_call start root sys ->reached root sys(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya9 start ws ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yaw en ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Y1D bs tx msg fence first en t/\Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot en t bs tx.
Proof.
intros D start builder root Sys Hit U P Floor Gap BL LT Work R Links Key New Run Time Seed.
pose proof(YiIc input ctxt s0 k lower lower D U P(N.le_refl _)en t target rv bs pl rows n bo arr tx log builder msg fence first
(Qaa.Yn _ _ _ _ _ _ Sys Hit)Floor Gap R Links Key(or_intror New)Run Time)as E.
split;[exact E|].
destruct Seed as(Rx&item&address&L&Place&Gaps&Loc&High&Rows&Saved).

pose proof(YvE en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
destruct(YiTc input ctxt s0 k lower root sys en t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)L target rv ws item kb
D(fun p u=>Yiak input ctxt s0 k sys p u D Sys)Map Sys Hit U P
(conj Place Rows)BL LT Floor Work(or_intror(Yk3 en bs tx msg fence first target New(proj2(proj2 Ix))))Key Run Time)as(Post&Next).
split;[split;[exact(proj1(proj2(proj2 E))X Rx)|]|].
2:{ exact(Y7c input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Sys Hit)U P Run Time Floor R target
(or_intror(Yk3 en bs tx msg fence first target New(proj2(proj2 Ix))))Key). }
exists item,address,L;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Saved))))).
Qed.
End TrackCache.
End QcYN.

Module QcYO.
Import Qux Qdr.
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
Import QaA Qb2 Qjg QIF Qbig QbiP Qbzq QhF Qw3 Qqp Qfn QbfZ Qar QT QU Qjd QrX QaC Qcb Qme Qd5 QQ Qab Qmt QJ Qac QvV QhH QbMH QqP QaI QN Qaq QHJ Qad Qct Qae QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.

Lemma Yiam {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
w2n ws<=w2n bs ->Ycd x ws bs ->YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
Ycd y ws bs/\YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros LowWs P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yis x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len a R W;apply Keep.
{ unfold YB in W;destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Earlier&Tree).
pose proof(YtL x hp item Tree base len Seg);lia. }
pose proof(YkU x hp ws item Low Ready base len R);unfold YB in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YqN x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros a Cell;apply Keep;[pose proof(YHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell);lia|].
exact(Ys0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma Yian(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier ret:
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first in
w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->
mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
Yb4 s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
account_snapshot s en bs tx/\
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X/\
reached(Yh guestFn_set_code)s YiD en/\
mapped en/\Tables en/\Yaw en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycy hp 32 a ->YB hp 32 a) /\
YgrG s en bs tx msg fence first hp/\Yfu s en tx msg/\YqM s en bs tx msg/\
Yj4 s en/\YEo s en bs tx msg fence first/\
evaluate(YiD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygri s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylo _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfwJ s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YMA s en bs tx msg fence first hp next
(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)
R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _)
(or_intror(Yka bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U)Links)as Le.
destruct(YgrH s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;split.
{ refine(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx&item&address&L& (Placed&Prefix) &Gaps&Loc0&High&Rows&Saved).
split;[exact(Yej en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(Yiam s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next
Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros a A U;apply W;[lia|now left].
- exact(YhNg s en bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)hp next L
BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(YgkV s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(Yns hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc0 s hp p H Ptr)in Bound;lia].
Qed.
End TrackCache.
End QcYO.

Module QcYP.
Import Qux Qdr.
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
Import QaA Qgd Qb2 QIF QbiQ Qb6 Qqp QbfY Qbii QbfZ Qar QY QT QU QrX QaC Qcb QQ Qab QJ QaV Qac Qni QCo QcYO QcUv QcQH QhH QiD Qaa QaI QN Qaq QHJ Qbp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yiao bs tx msg fence first pl rows n bo arr log buf ws kb X(s t:state 64 HostMemory.HostMemory)ptr len key st pad frontier ret lower:
let builder:=BuilderKeyBuffer buf in
let Hold:=fun u:state 64 HostMemory.HostMemory=>Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X in
w2n frontier<=w2n ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Hold s ->
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
Yb4 s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->
mapped x ->YiIM bs tx msg fence first s x hash ->(forall a,Ycy hash 32 a ->YB hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Hold x ->Y1D bs tx msg fence first x y/\Hold y/\account_snapshot x y bs tx) ->
(forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->YiIM bs tx msg fence first s x hash ->Ya x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Hold x ->Y1D bs tx msg fence first x y/\Hold y/\account_snapshot x y bs tx) ->
Hold t/\account_snapshot s t bs tx.
Proof.
intros builder Hold Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(Yian cacheTag s t bs pl rows n bo arr tx log buf msg fence first ws kb X ptr len key st pad frontier ret
Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run)
as(en&fin&hp&Snap&Held&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiIM bs tx msg fence first s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YK8 s en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yd0 en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiD en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaO _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiIM bs tx msg fence first s x hp/\Hold x/\account_snapshot s x bs tx).
assert(Current:forall x,I x ->Yam x bs pl rows n bo arr tx log builder msg fence first).
{ intros x(((_&_&P&_) &_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E(Px&Hx&Sx);split;[|split;[exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT E Hx)|exact(YdZ s x y bs tx E Sx)]];pose proof Px as((L&_) &_).
apply(YiIN bs tx msg fence first s x y hp Px).
refine(conj(Yce x y E L)(conj(YK8 x y(Ymx x y E))
(conj(Ya1 x y _ _ _ _ _ E)(conj _
(Ygy x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygrk en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(conj Held Snap))).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
destruct Px as(Px&Hx&Sx);split;[|split;[exact(YiTW cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X p top BL LT Frame Keys Hx)|
exact(Yci s x y bs tx Sx
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y p Hx
(table_heap_before _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)
(fun a _=>table_older_words _ _ _ _ Frame a))) ]].
apply(YiIN bs tx msg fence first s x y hp Px).
destruct(YgrI x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(Yty x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)
p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YK8.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Yc0 x p q H Q)in Bound;lia].
+apply(YgkV x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot(Px&Hx&Sx)Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
destruct(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty Hx)as(E&Hy&Sy);exact(conj(YiIN bs tx msg fence first s x y hp Px E)(conj Hy(Yci s x y bs tx Sx Sy))).
- intros b x y v Which Hit Inh(Px&Hx&Sx)Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
destruct(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty Hx)as(E&Hy&Sy);exact(conj(YiIN bs tx msg fence first s x y hp Px E)(conj Hy(Yci s x y bs tx Sx Sy))). }
exact(proj2(Move fin t(YQ _ _ _ _ Run M)Back Pfin)).
Qed.
End TrackCache.
End QcYP.

Module QcYQ.
Import Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab.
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
Import QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae QcYJ QcYK QcYL QcYN QcYP QcUv QhH QEl Qar Qcd Qai QaC QgZ Qa8 QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).


Lemma Yiap input ctxt s0 k lower(en z:state 64 HostMemory.HostMemory)result child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(result,z) ->lower<=clock z ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->Ybt en log ->
(exists key,Yj en message 32=panSem.Word key/\
w2n child+280<=w2n(message+n2w 32)%w/\Ycb en bs tx msg fence first key) ->
YiTX cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start M Base U P Reach End Cut Before After Work Names(addr&Target&Above&Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run Seed.
pose proof(YaO _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof Seed as(_&item&address&L& (Placed&Cache) &_&_&_& (_& (_&_&_&_&_&Rx&_) &_) &_).
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Wbase&Span).
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(Yb9 en x bs tx msg fence first key Pass Held)as Made.
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
pose proof(Yn _ _ _ _ _ _ Reach At)as Root.
pose proof Rx as(_&_&_&_&_&_&_&BL&_&_&_&_&Bs&Ts&_).
assert(Jx:Ybt x log)by exact(Ymb Qcx.finish_body en _ x log(proj1 Me)ltac:(split;reflexivity)At Names).
pose proof(proj2(Yiag input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(Low:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
exists ws,kb.
refine(Yiao cacheTag bs tx msg fence first pl rows n bo arr log buf ws kb X x y hp len key _ _ _ rv lower
(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(Yfst start x M Base Root)Low Run ltac:(lia)_ _).
- intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _ Hu.
refine(Yiaj cacheTag start x u v bs pl rows n bo arr tx log buf msg fence first tab hash desc w ws kb X
M(Yn _ _ _ _ _ _ Root Hit)Rx Lu Hash Q Before After _ Slot T K V Body Hu).
exact(Ymb Qcx.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At Hit)Names).
- intros b u v w hash Which Hit Mu((Lu&_&Pu&_) &_)Name Body TimeV Hu.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Pu base Rx)as Ru.
pose proof(Yb9 x u bs tx msg fence first key Pu Made)as Ku.
destruct Which as[->| ->].
+exact(Yial cacheTag input ctxt s0 k lower x u v key w bs pl rows n bo arr tx log buf msg fence first ws kb X
D Root Hit U P Low ltac:(lia)Before After Work Ru Lu Name Ku Body TimeV Hu).
+assert(Ju:Ybt u log)by exact(Ymb Qcx.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At Hit)Names).
pose proof Ru as(h&_&_&_&_&_&Lim&BLu&TL&MF&Ff&Fh&Bu&Tu&_).
pose proof(proj1(Yiag input ctxt s0 k x _ u bs tx log D Root Hit Bu Tu(proj1 Ju)BLu))as Buf.
assert(Order:Yaj bs tx)by(split;[apply YlF;lia|lia]).
assert(E:Y1D bs tx msg fence first u v).
{ pose proof(YiIY input ctxt s0 k D)as Clear.
refine(YiIR bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiIf i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*right.
exact(Yb9 u i bs tx msg fence first key Pi(Yb9 x u bs tx msg fence first key Pu Made)).
*exact(Ymb Qcx.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(Yn _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(Ymb Qcx.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }

exact(conj E(Yiah cacheTag start u v bs pl rows n bo arr tx log buf msg fence first key w ws kb X
M(Yn _ _ _ _ _ _ Root Hit)Order Gap After Ru Lu Ju Buf Name Ku Body E Hu)).
Qed.
End TrackCache.
End QcYQ.

Module Qq6.
Import QlB.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA QdC Qau Qc4 QaX Qbe Qaj QcO QbB Qa4 QQ QaL Qcm Qab Qai QaE QJ Qac Qu6 Qjf Qiv Qwx Qwu Q7h QcY5 QcYG Qtd QtO Qie QcKv Qaa QN QG Qat Qaz QcYH QcYQ QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem Yiaq input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->cut<=high ->
YbM bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
Yiab start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
refine(Yiac input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Res H High Geo Addr _).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag
child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Ty Out ws kb Work Key0 Seed Hit Fc Links Names Sp message key Cell Bound Made.
destruct Geo as(BL&Bo&Arr&Tx&_).
exact(Yiap cacheTag input ctxt s0 k(cut+1)en z(Some result)child message bs pl rows n bo arr tx log buf msg fence first ws kb _
D M Base U P Hit BodyRun ltac:(lia)BL ltac:(lia)Work Names(ex_intro _ key(conj Cell(conj Bound Made)))).
Qed.

Theorem Yiar input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->cut<=high ->
YbM bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
YiZj start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
destruct(Yiaq input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step)as(Store&Motion&_).
exact(conj Store Motion).
Qed.
End Qq6.

Module QcYR.
Import Qkn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeC QkN Q8T Qar QgA QkA Qh7 Qfb Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qaj QcO QaC QbB Qa4 QQ QaL QbP Qcm Qab QjZ Qzg Qai QaE Qcu QAt QqG QoF Qer Qew QdK QnH QJ Qac Qag QtQ Q7N QqW Q0o Qpu QlZ QHC Qia QyB Qcy Qaa QN QnX QG Qat Qba Qiv QrS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qie QxV.
Local Opaque evaluate Yi guestAst.
End QcYR.

Module QcYS.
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
Import ListNotations.
Import QaA QeC QcM Qjg QhF QfJ Qar Qxs Qb5M QaC QaL Qcm Qai Qb4C Qer Qew QdK QJ QtQ Qfy QcKT QqW Qie Qia QcT1 QaI Qb4y Qaq Qas QG Qad QcL QcVA QhH.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QuQ QxV QcYR.
Local Opaque evaluate guestAst.
End QcYS.

Module QcYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi7 QeC Qi4 QiF Qar Qau QgA Qh7 Qfb Qet Qan QaJ QZ Qc4 QaX Qbe Qb4 QfN Qak QbY QaF QbM Qaj QcO QaC QkU QbB Qa4 QQ QaL QbP Qab QjZ Qai Qcz QaE Qcu QqG Qer Qew QdK QJ Qac Qag QtQ QxL QcVB QcL2 Q7N QqW Q0o Qpu QlZ Qie QuQ Qia QcVC QcVD QeN Qkm Qaa QaR QN QG Qat Qba QoN Qav Qiv QyB QnZ QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcVE QxV QcYR QcYS.
Local Opaque evaluate Yi guestAst.
End QcYT.

Module QcYU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeC Qi4 QfY Qar Qan QaJ Qc4 QaX Qbe Qb4 Qak QaF QbM Qaj QaM QcO QaC QbB Qa4 QQ QaL Qcm Qab Qai QaE Qcu Qer Qew QdK QnH QJ Qac QtQ Qov Qiv QqW Q0o Qie QuQ QcVE Qcf QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qtx QxV QcYR QcYS QcYT.
Local Opaque evaluate Yi guestAst.
End QcYU.

Module QcYV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QdC Qan QaJ Qbe QaF QbM QoH QaC Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qac Qag QtQ QuG Qov Qmq Qjf Qkt Qiv Qso Qlg QqW QuQ Qtx Qj1 QkC QkK QcJ Qcy QaR QN QhQ QG Qba Qaz Qct QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qu8 QxV QcYR QcYS QcYT QcYU.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


End Driver.
End QcYV.

Module QdD.
Import Qln QcVi QcYV QxV QlB Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK Qik QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qkt Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yias(start:state 64 HostMemory.HostMemory)lower:=
setter_tables_from start lower/\Yii start lower/\
Yiu start lower/\
YiVg start lower/\
YqB start(lower+1) /\ YZk start(lower+1) /\
Ygi start(lower+1) /\ YvN start lower.

Definition Yb1(start:state 64 HostMemory.HostMemory)lower:=
forall high,lower<=high ->Yias start high.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition Yiat(start s:state 64 F)lower:=
YiUX start s(lower+1)bs tx msg fence first(payment_history L s) /\
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD L s a lower ->L a ->forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->
YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a lower ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Definition Yiau(start s:state 64 F)lower:=
Ykb s lower L/\
Yiat start s lower.

End Driver.

Lemma Yiav(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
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
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
Yiau bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower ->
YiVd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry(Fuel&Step&Finish&Dispatch).
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
destruct(Ycu _ _ _ U P)as(Up&Sp).
refine(YiVk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance
(conj Fuel(conj _(conj Step(conj Finish Dispatch))))).
refine(YiVq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
(fun high H=>proj1(proj2(proj2(proj2(Seeds(high+1)ltac:(lia))))))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal
Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlD _ _ _ _ O))input ctxt s0 k D eq_refl Up Sp(YiT _ _ Ready)Auth(Y4f start lower(lower+1)ltac:(lia)Prologue)
ltac:(lia) (proj1 Geo)_ Entry _).
- destruct Geo as(_&A&B&C&_);lia.
- intros high H Pair Heads Pass.
refine(YiZn input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At H Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady Pass
(Yiar input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yej x bs tx msg fence first _ owns(proj1 R)Sub)Link)).
Qed.
End QdD.

Module QrB.
Import QxV QcVi Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK Qik QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qkt Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Lemma Yiaw input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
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
Ykb s lower L ->
YiUX start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
YiLN s(lower+1)bs tx msg fence first L/\
(forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch.
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
destruct(Ycu _ _ _ U P)as(Up&Sp).
split.
- exact(YiVi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch).
- intros x Past On Time.
refine(YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj _ Step))Dispatch x Past On ltac:(lia)).
refine(YiVq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
(fun high H=>proj1(proj2(proj2(proj2(Seeds(high+1)ltac:(lia))))))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal
Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D eq_refl Up Sp(YiT _ _ Ready)Auth(Y4f start lower(lower+1)ltac:(lia)Prologue)
ltac:(lia) (proj1 Geo)_ _ _).
+destruct Geo as(_&A&B&C&_);lia.
+intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))).
+intros high H Pair Heads Pass.
refine(YiZn input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At H Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady Pass
(Yiar input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
intros z((R&Link) &_).
exact(conj(proj1 R)(conj(Yej z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
Qed.
End Driver.
End QrB.

Module QcYW.
Import QlB QcQr QcP4 Q7h QkP QrS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA QRN Qyn QkP Qbwq Qbv6 Qbyx QbvY Qbyz Qdg QY Qau QgA Qh7 QZ Qc4 QaX Qbe Qap QfN QbY Qaj QcO QbB Qa4 QQ QaL QbP Qab Qzg Qai Qcg QJ Qpu QlZ QcQ0 QcPx QHC Qkm Qqe Qaa QN QG Qi8 Qad QoN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qwx Qwu Qu6 Qa2 QjB Qk8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA Qdg QY Qd1 QgA Qcx Qix Qdh Qc4 QaX Qbe Qap QfN QbY QaF QaO QcO QaU QaY QbB Qa4 QaL Qcm Qzg Qai Qcg QJ Qac Qpu QlZ QcQX QcQ1 QcQ3 QHC Qaa QN QG QIg Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

 
Lemma Yiax input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->
forall x y j,QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->YbR start x ->YbS(dec_clock x)y j ->
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
(YiIb start(clock y) ->YiIX start ->YiJV x ->YiJW start x y ->YiJU start x y bs tx msg fence first) ->
YeP x y bs tx msg fence first.
Proof.
intros D start Layout U P Res H x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
assert(Effect:forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
Yj y msg 32=Yj x msg 32/\YiHf x y bs tx msg fence first parent prev rest).
{
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJT input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiIc input ctxt s0 k(cut+1) (clock y)D U P Low) (YiIY input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)|
(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiHk x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiHl x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
}
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya3 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(_&_&_&Pass&_).
exact Pass.
Qed.
End QcYW.

Module QrT.
Import QxV QcVi Qab Qaa Qaj QaM QrB QcYW QcQt Qau QcO QbM Qac Qzg QlZ Qpu Q7h QbB QcQ1 QPH Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK Qik QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qkt Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Lemma Yiay input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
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
Ykb s lower L ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
YiUX start s(lower+1)bs tx msg fence first(payment_history L s).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch.
assert(Map:mapped start)by exact(conj Code(YR _ _ _ D)).
pose proof(YiVi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
 
enough(All:forall(budget:nat)high,lower<=high ->clock s<high+1+N.of_nat budget ->
YD QG.entry_call start high ->YC QG.entry_call start high ->
YiUX start s(high+1)bs tx msg fence first(payment_history L s))
by exact(All(N.to_nat(clock s))lower ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- intros x y j Past On Run Next Lx Ly Time.
pose proof(YaE _ _ _ _(Yck s x Past)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia.
- destruct(Ycu _ _ _ Uh Ph)as(Up&Sp).
pose proof(IH(high+1)ltac:(lia)ltac:(lia)Up Sp)as Earlier.
destruct(Seeds high H)as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history L s x ->Yao Yar x=true ->high+1+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(Yiaw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s(high+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Cases:YiLQ start s(high+1)bs tx msg fence first L pl rows n bo arr log buf).
{ refine(proj1(YiVo input ctxt s0 k s high bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp(YiT _ _ Ready)Auth(Y4f start high(high+1)ltac:(lia)Prologue)ltac:(lia) (proj1 Geo)_ _ _ _ _ _)).
- destruct Geo as(_&A&B&C&_);lia.
- intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry ltac:(lia)))))).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time))).
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
- refine(YiZn input ctxt s0 k s high high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _
(Yiar input ctxt s0 k high high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
+intros z((R&Link) &_).
exact(conj(proj1 R)(conj(Yej z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
intros x y j Past On Run Next(Lx&Hist) (Ly&_)Time Work Bank Keys Done _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Heads x Hist On ltac:(lia))as(_& (Full&FloorX&Owner&Order) &_&JournalX).
destruct(Yia start x bs tx msg fence first Full FloorX Owner)as(Res&Logs).
refine(Yiax input ctxt s0 k high s bs tx msg fence first D Layout Up Sp Clean At
x y j Past On Run Next Time Bank Done Full FloorX Owner Order _).
refine(YiJc start x y j bs pl rows n bo arr tx log buf msg fence first floor
Map(Qau.Yae _ _ _ D) (N.le_trans _ _ _ Sponge Low) (Journal x(Yck s x Past))
(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ At(Yck s x Past)))Bank Full Owner FloorX
(proj1(proj2(proj2(proj2(proj2(JournalX Past Lx x eq_refl))))))_
(proj2(proj1 Lx))Geo Run Next Done Keys
(Cases x y j Past On Run Next Lx Hist Ly Time Work Bank Full FloorX Owner Order Res Logs Done)).
destruct Geo as(_&_&_&Limit&_);lia.
Qed.
End Driver.
End QrT.

Module QcYX.
Import QaM QbC Qdw QOf QahE Qbx QaiE.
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


Import Qaux Qauy Qcw.


Import Qah QazD Qw2 Qd2 QeE Qbk QfC Qauz Qez Qb1 QaA QCb Qa8 Qa9 QaY Qaf QaB Qaz Qtc QaH QahE Qdw Qbx QaiE QrN QazE QaC QcN QaW QaQ QZ QY QbZ QvT Qts Qb4Y Qb4u QaL Qdk Qe3 Qmb QaE Qbn Qf8 Qag Qat Qac Qayx QcF Qaz0 Qaz3 QayQ Qayw Q6H QcTA QazF QcTB QcTp Q1H Qaq Qsl Qkj Qas QcTf QcTw Qdr Qahk Qb5 QbV QbR Qar QnS QBS QT QKQ QU Qcc QbC Qau QKd Qan Qaj Qev QF0 Qa1 QQ Qdn Qrr Qab Qai Qn1 Qc1 QJ QiB QqU Qfd QQd Qv2 Qaa QN QG QTl Q90 QOf Qad Qbi Qs7 Qgd QcQD Qg6 QcTY QjY Qavb QPd Qct QQb QcH8 QcTv QrT QdS QcTC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN QNF QKd QLG.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yiaz input ctxt s0 k out sys sc lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached body sys Yhe sc ->lower<=clock sc ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
YcG sys bs ->
(exists b pl0,reached QG.entry_call start YaV b/\Ya b(strlit "pl")pl0) ->
Yaw sc.
Proof.
intros D start Out Site U P W Time S CellFit Index(b&pl0&Beacon&Pl).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yef8 sys sc(proj1 Ms)W)
as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&
Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeFy start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Catalog).
rename keybuf into buf.
pose proof(YeCS start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(Yef9 mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
set(ent:=set_locals ls(dec_clock mid))in*.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhE _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7h input ctxt s0 k sys target D At Origin)as(owner&OwnB&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as<-.
destruct(Y4s start sys target M Base At Origin)
as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yo0 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yva input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_&_&_&h&dir&parts0&records0&zones0&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeGD start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
assert(Observed:
(YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeGB bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(probeHp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGE input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).

destruct(YtI start sys mid lower M Base FreshSite U P Before Fresh)as(base&H&TsMid&_&Dfresh&Bfresh&Older).
pose proof Group as(_&_&_&_&_&_&BsEnd0&_&_&Ts0&_).
rewrite Ts0 in TsMid;injection TsMid as<-.
pose proof(Yhrw start sys mid lower M Base FreshSite U P Before Fresh)as LinkMid.
assert(Links:Yaw mid).
{ apply LinkMid;intros block h1 Bg Hh;rewrite Stored in Bg;injection Bg as<-.
split;[lia|split;[|exact Index]].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;lia. }
destruct(YeHA input ctxt s0 k b sys ext_body ent pl0 target lower D Beacon Pl At Origin Before U P Visit)
as(nib0&N0&Nlow&Sponge&_).
pose proof(YiOz start sys target M Base At Origin)as AlT.
destruct(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as(Ge&Ce).
pose proof(YiQK input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit KeyFit KeyEarly ltac:(lia)
AlT Lo Near Addr U P(Yce mid ent eq_refl Links)Call PostTime)as Post.
destruct(YGZ bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Tables as(hr&oldr&freshr&Ptr&A&Hi&BsFit&TxFit&_).
destruct(Y0T sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start sc next M Base Full Hn)as Aln.
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQb.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame ready sc hr next bs pl rows n bo arr tx log buf cell directory floor
Mr Tables Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H0=>Keep a H0)Keys)as(WGroup&_).
refine(Y5F ready sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Tables WGroup hr next Ptr Hn ltac:(lia)
Dom Byte _(Yce post ready eq_refl Post)).
intros h0 a0 E _ F;unfold Yo in Ptr,E;rewrite Ptr in E;injection E as<-;exact(Keep a0 F).
Qed.
End QcYX.

Module QcYY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb2 Qcw QBA QY QT Qah QbZ Qks QU QacF Qaca QacC QSJ QYN QZX Qnk QaiL QAN Qau QbG QacU Qce Qac9 Q5X QacZ Qan QZ Qap Qaj QaH QQ QOg QIl Qa8 Qab Qai Qbn Qjs Qf8 Qaf QJ QaV Qac QKg Qaa QN Qaq QiW QG QL8 Qad Qbt Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yib0 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
(j=168 \/j=176) ->Ygb en(child+n2w j)%w ->Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg(j-16)=Yj gate msg(j-16) /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:YWN j/\ j<>64/\ j<>184)by(destruct J as[->| ->];unfold YWN;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRH start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w(j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykt en msg x/\Ykt en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(YdbS en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9l input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdbT en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykt en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHb owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YRJ en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Theorem Yib1 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
(j=168 \/j=176) ->Ygb en(child+n2w j)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yj ended msg(j-16)=Yj en msg(j-16) /\Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9Q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yib0 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(MsgKeep&Held).
split.
{ change(Yj(Yl ended)msg(j-16)=Yj en msg(j-16));rewrite Final,Exit,Z.
change(Yj z msg(j-16)=Yj en msg(j-16));rewrite MsgKeep;unfold Yj;apply Obs.
left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QcYY.

Module QcYZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcYY Qbz Qb8 Qak7 QaA QBA QY QT QbZ Qks QvT Qau Qan QZ Qaj QDQ QaH QQ QaL Qa8 Qe3 Qyh Qmb Qab Qai Qbn QcGQ Qaf QbnM QJ QaV Qavy Qac Qfc Qaa QN QiW QG QaiN Qad Qbp QVA.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yib2 input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
YfV s msg bs ->YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ydc s child msg ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->Ybg s child msg ->Yj post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj post msg 32=Word ptr) /\Ybg post child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run AtPost Links.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeHj sys s post(YP _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
pose proof(YhqJ input ctxt s0 k s child D
(Yn _ _ _ _ _ _ Root(Yqm s))(proj1(proj2 Layout)))as Height.
assert(Keep:forall finish,YBD false s finish t(ValWord child) ->
Yj finish child 16=Yj s child 16 ->Yj finish msg 32=Yj s msg 32 ->Ybg finish child msg ->Yj post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj post msg 32=Word ptr) /\Ybg post child msg).
{ intros finish(z&Site&Eq&Tail)S R Lk.
assert(z=post)by(exact(YdbP sys z post(YP _ _(proj1 M0)_ _ Sys)(Yn _ _ _ _ _ _ Child Site)AtPost));subst z.
split.
2:{ split;[|exact(Ynu finish post child msg(f_equal fst Eq)Lk)].
destruct Inputs as(ptr&Low&High&_&Field&_).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite<-Field,<-R;unfold Yj;now rewrite(f_equal fst Eq:memory post=memory finish). }
rewrite<-Height,<-S;unfold Yj;now rewrite(f_equal fst Eq:memory post=memory finish). }
destruct(Yd9S s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Keep s Skip eq_refl eq_refl Links). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:YgX depth msg te)by(unfold YgX,Yj in*;now rewrite Mem).
assert(Args:YfV depth msg bs)by(unfold YfV,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YBY s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPf raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfV dispatch msg bs)by(change(YfV(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcV dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydc dispatch child msg).
{ change(Ydc(Yl dispatch)child msg);rewrite Frame;change(Ydc depth child msg);unfold Ydc,Yj in*;now rewrite Mem,Gl. }
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaO _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:Ygb dispatch(child+n2w 168)%w)by(apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Keep finish Exit).
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:Ygb dispatch(child+n2w j)%w).
{ apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdbV input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }

- apply Words;cbn;auto.
- assert(O:Ygb dispatch(child+n2w 112)%w).
{ apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ydfd input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys
(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval)as R32.
change(Yj(Yl finish)msg 32=Yj s msg 32);rewrite End;change(Yj ended msg 32=Yj s msg 32);rewrite R32.
change(Yj(Yl dispatch)msg 32=Yj s msg 32);rewrite Frame;unfold Yj;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem).
- assert(Pair:forall j,j=168 \/j=176 ->
Yj finish msg(j-16)=Yj s msg(j-16) /\Yj finish child j=Yj s child j).
{ intros j J.
assert(O:Ygb dispatch(child+n2w j)%w).
{ apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(Yib1 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys
(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord J O Eval)as(Wm&Wc).
unfold Yj in Wm,Wc|-*.
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Wm,Wc,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;auto. }
destruct(Pair 168(or_introl eq_refl))as(MA&CA).
destruct(Pair 176(or_intror eq_refl))as(MK&CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold Ybg,Yaa;unfold Yj in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End QcYZ.

Module QcYa.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qak6 QcC5.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QKg QacV QacU QiW QIl QaF QacX QacZ Qaca QOg QSJ Qbc.
 
Theorem Yib3 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,en))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 112)%w ->Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 32=Yj gate msg 32/\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRH start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w 32)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+32)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykt en msg x/\Ykt en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd9g en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YhiG input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd9h en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykt en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHb owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YRJ en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QcYa.

Module QcYb.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qak7 QcC5 QcYa.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW QacW Qacb Qak6.
 
Theorem Yib4 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,en))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
Ygb en(child+n2w 112)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yj ended msg 32=Yj en msg 32.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YhiC input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yib3 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Recipient&_).
change(Yj(Yl ended)msg 32=Yj en msg 32);rewrite Final,Exit,Z;change(Yj z msg 32=Yj en msg 32);rewrite Recipient;unfold Yj;apply Obs;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcYb.

Module QcYc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb2 Qcw QBA QY QT Qah QbZ Qks QU QacF Qaca QacC QSJ QYN QZX Qnk QaiL QAN Qau QbG QacU Qce Qac9 Q5X QacZ Qan QZ Qap Qaj QaH QQ QOg QIl Qa8 Qab Qai Qbn Qjs Qf8 Qaf QJ QaV Qac QKg Qaa QN Qaq QiW QG QL8 Qad Qbt Qae QcYY QcC5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
 
Theorem Yib5 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,en))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
(j=168 \/j=176) ->Ygb en(child+n2w j)%w ->Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg(j-16)=Yj gate msg(j-16) /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:YWN j/\ j<>64/\ j<>184)by(destruct J as[->| ->];unfold YWN;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRH start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w(j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykt en msg x/\Ykt en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(YdbS en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YhiG input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdbT en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykt en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHb owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YRJ en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.

Theorem Yib6 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,en))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
(j=168 \/j=176) ->Ygb en(child+n2w j)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yj ended msg(j-16)=Yj en msg(j-16) /\Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YhiC input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yib5 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(MsgKeep&Held).
split.
{ change(Yj(Yl ended)msg(j-16)=Yj en msg(j-16));rewrite Final,Exit,Z.
change(Yj z msg(j-16)=Yj en msg(j-16));rewrite MsgKeep;unfold Yj;apply Obs.
left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QcYc.

Module QcYd.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 Qap QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qb7 Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ Qd3 Qxi Qf4 QbF Qxk QFn Qfi Qcp QeP QjI QiH Qly Qayn Q5r Qb0L Q6m.

Import Qda.
Import QN QT QJ Qaf QaN Qeq QcG Qfh QcU Qdu QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 QeB Qbx QaY Qae QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 Qau QY QU Qaw Qak Qdm QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qaz Qfx Qa5 QdS Q6t Qv2 QQd QKQ QOf QPd Qdi Qabn Q7P Qxz QbO Qbv Qe0 Q5X QacT Qyh QvT QDQ Qts Qg7 Qa3 Qab.

Import Qce Qc8.

Import Q8E Qat QaE QazL Qd4 QaiN QaiO QaiQ Qacc Qar Qao Qcq QgK QFb Qsm QiL Qahk Qh8 Qq2 Qa7.


Import Qca.

Import QbG Qac3 QVW Qac4 QBJ Qabz.


Import Qgr Qad1.


Import Q7J Q8k QYU Q6i Q7K QYN Qajs Qad QAN QCr QZ Qac8 QaiU QaiT QwC QhE Qb8 Qbz Qbh QcA QacA QFG QaI Qun QaiV QaiW QacG QaiX QaiY QacV QacU QacX QacZ Qaca QaiL QES QaiC Qbs Qaan QaA Qaq QfL QhZ Qb2 Qcl QfZ Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 Qfj QfK Qgf Qgb Qg0 Qdj Qi9 QBI QdM QaG QpF QfB Qbo Qfl QvH Qve Qfk QzI Qdn Qbf Q0d QLu Qu0 QMt QkZ Q85 QP4 QDZ Qvp Q5k Q8e.

Import QIl QPZ QacH QiW.

Import QSJ Q7m Q5P QAI QacS.

Import Qaam Qb9 Qas QcW QgD Qeb Qno QbA Qbt Qb0K QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qf8 QE7 Qbn Qks Qac9 Q5q QacC QacE QacF QbZ Qap Qjs QZX QKg QmA Qky QYB QaO QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qjn QZl Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP QbX QaF Q0e Qb7 Q5p Qjq QnO QaX QdG Qe3 Qdk QbI Qrq QT1 Q41 QSU QPJ QrA QTh QTk Q15 Qfu Qaab QbD Qc0 QaZ QL8 Qn4 QiB QgB QO8 QtT Qa0 Qo0 Qbc QdI Qabv QcN Qii Qbg QeT Qqr Qlt QhR Q63 Qac5 Qac7.
Import ffi.
Import Qvf QBu QbU Qfa Qwr Qd9 Qsg QxS Qb4 QaJ Qep Qbm Qat QaD QGE QiN QcZ Qta Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye Qa3 Qdh QF9 QFR Qgn Qf4 Qd3 Qi8 QbY QGx Qnu QbF QIs QzB Qxi QeZ Qt7 QqN QcP QqR QdO Qbi Qbu Qbw QaU Qcy QwJ QDY QnV QjH QgN QI2 Qmp QMH QVz Qdd QaA7 QgI Q8L QdP QAv QcD QaA5 Qbq QaG QaK QPY QaAA QjD QaP QaAB Q0D QUx Qow.

Import QI3 QI9 QQj QwF Qy9 Qjp QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaEv QaEw QaMt.


Import QbL QacB QKQ Q6U QacD QaEx QaAc Qkw Qa5u.


Import Qcp QeP QjI QiH Qb9 QbA Qdj Qft QfO Qcq QaS QbG QHu Qb0K Qb0M Q5X QL8 QKg Q8W Qce QAN Qabu Qnk QhE Qun.



Import QaiC QYc Qac3 QacF QSJ Q7J QYN Qajs Qaca Qacb QaiM QacW QacG QaiP Qb0L Q6m QacT QaiQ Qacc QcC5 Q8E QbT QcYY Qbz Qb8 Qak7 QaA QBA QY QT QbZ Qks QvT Qau Qan QZ Qaj QDQ QaH QQ QaL Qa8 Qe3 Qyh Qmb Qab Qai Qbn QcGQ Qaf QbnM QJ QaV Qavy Qac Qfc Qaa QN QiW QG QaiN Qad Qbp QVA QcC6 QcYZ QcYb QcYc.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yib7 input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
YfV s msg bs ->YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ydc s child msg ->
evaluate(preparation,s)=(None,t) ->
Ybg s child msg ->
Yj t child 16=Word(n2w 0) /\Yj t msg 32=Yj s msg 32/\Ybg t child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Links.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YhqJ input ctxt s0 k s child D
(Yn _ _ _ _ _ _ Root(Yqm s))(proj1(proj2 Layout)))as Height.
destruct(YaN YI preparation s)as(work&Wk).
destruct(YBd s t work(proj1 M)Run Wk)
as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem.
split;[unfold Yj in*;rewrite Mem;exact Height|split;[unfold Yj;now rewrite Mem|exact(Ynu s t child msg Mem Links)]]. }
pose proof(Yec0 s)as Prep.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:YgX depth msg te)by(unfold YgX,Yj in*;now rewrite Mem).
assert(Args:YfV depth msg bs)by(unfold YfV,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yo;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|
exact(Qbh.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YBY s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPf false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfV dispatch msg bs)by(change(YfV(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcV dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydc dispatch child msg).
{ change(Ydc(Yl dispatch)child msg);rewrite Frame;change(Ydc depth child msg);unfold Ydc,Yj in*;now rewrite Mem,Gl. }
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaI,dispatch))))by(pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->Ygb dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
assert(O:Ygb dispatch(child+n2w 112)%w)by(apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(MEnd:memory t=memory finish)by exact(f_equal fst EndPrep).
assert(EndMem:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
assert(DispatchMem:memory dispatch=memory depth)by exact(f_equal(@memory _ _)Frame).
assert(Slot:forall j,j<=232 ->Ygb dispatch(child+n2w j)%w).
{ intros j Fit;apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))as Here.
assert(Words:forall base off,Yj ended base off=Yj dispatch base off ->Yj t base off=Yj s base off).
{ intros base off Same;unfold Yj in*;now rewrite MEnd,EndMem,Same,DispatchMem,Mem. }
split;[|split].
- rewrite(Words child 16);[exact Height|].
exact(YhiU input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 16 D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Slot 168 ltac:(lia))ltac:(cbn;auto) (Slot 16 ltac:(lia))Eval).
- apply Words.
exact(Yib4 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Slot 168 ltac:(lia)) (Slot 112 ltac:(lia))Eval).
- assert(Pair:forall j,j=168 \/j=176 ->Yj t msg(j-16)=Yj s msg(j-16) /\Yj t child j=Yj s child j).
{ intros j J;destruct(Yib6 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Slot 168 ltac:(lia))J(Slot j ltac:(destruct J as[->| ->];lia))Eval)as(Wm&Wc).
split;apply Words;assumption. }
destruct(Pair 168(or_introl eq_refl))as(MA&CA).
destruct(Pair 176(or_intror eq_refl))as(MK&CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold Ybg,Yaa;unfold Yj in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End QcYd.

Module QcYe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaur QmW Qaan Qaus Qaq QcW QaA Qtc Qar QFF ProtectedGlobal Qah Qa3 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qc26 Qn6 QaR Qyk Qauu.
Theorem Yib8 {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
Y7 s bs tx msg fence first owns ->
YEX s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(YkP,s)=(Some(panSem.Return rv),t) ->
Y7 t bs tx msg fence first owns/\
YEX t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbG k _(Ybx k 5)YkP(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(YeFk s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeFZ s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(YhRS s t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg ltac:(lia)_ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End QcYe.

Module QcYf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qauu Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QacS QaA Qs7 Qtc QEY QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import QAS QcYe.
Theorem Yib9 {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
YaU en bs tx msg fence first(Yah owns packet stop) /\
Yf7 en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\(let Inv:=YeHp bs pl rows n bo arr tx log buf cell directory msg fence first floor(Yah owns packet stop)in
Inv mid ->Inv t/\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeFi s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room
&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeFf s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(Yczv s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
split;[exact Room|split;[exact Span96|]]. intros Inv Mid.
destruct(YeHq mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Mid)as(Pt&Pc).
destruct(Yib8 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop) (w2n stop-w2n packet)(fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc&Words).
split;[exact(YeHq last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj Lt Lc))|].
intros a Small;rewrite(f_equal(fun x=>memory x a)Final:memory t a=memory last a),(Words a Small).
exact(f_equal(fun x=>memory x a)Post).
Qed.
End QcYf.

Module QcYg.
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

Import QcYf QAS.
Theorem YibA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YgX process msg te/\
Yaj bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV process msg bs/\
Yf7 process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaU process bs tx msg fence first owns/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\(let Inv:=YeHp bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
Inv mid ->Inv returned/\forall a,w2n a+8<=w2n packet ->memory returned a=memory mid a).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeGG input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&tx&log&buf&directory&floor&fence&first&JournalName&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Y8s input ctxt s0 k call msg lower D Full U P Time Msg)
as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd7t input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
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
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yib9 wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yz5 call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)
as(process&mid&frame&top&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y49 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YBY wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YOx wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y0h wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YgX process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaO _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:Yl fin=Yl last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End QcYg.

Module QcYh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjP Qb8 QY QU QaN QcI QaL QmW Q6k Qbv Qai Qe6 QbD Qaf Qdu QJ Qbz QCW Qfd Qfc Qaa QN QG QNE Qam Qi2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Parameters SourceSemantics.
Lemma YibB input ctxt s0 k lower s t frame msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->

evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
((forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart) ->
Ybg after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgF _ _ _ _ process_open_site _ _ _ _ _(reached_root Ych s)Run)as(b&z&Path&At&_&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y9X L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(YZU _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YA5 _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Yd3V s b msg Path Msg)as(Bm&Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
destruct(YdEn input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs)as((tb&_&H168&H152) &L176&_).
split;[|exact L176].
unfold Yaa;unfold Yj in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End QcYh.

Module QcYi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QaA QbV QBA Qar QY Qacd QT QU Qcc QbG Qan QaF QaH QaL Qa8 Qmb Qbv Qai Qavw Qav4 Qaf QbnM QJ Qavy Qac QcW Qfc Qaa QN QG QrN QbO QcYg QVA Qtc QcYh Qac2 Qb8 QcYZ Q5q.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YibC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->
exists after before last packet tx log buf dir floor msg fence first stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after/\Ya after(strlit "msg")msg/\
reached Yax after prepared ready/\
reached body sys Yfc before/\Ya before(strlit "out")packet/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
system_builder_geometry sys bs tx arr buf floor/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaU ready bs tx msg fence first owns/\
Yf7 ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\Yj ready child 16=Word(n2w 0) /\
Yj ready child 112=Word msg/\
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj ready msg 32=Word ptr) /\Ybg ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
forall y f z,reached body sys Yax y ->
evaluate(Yax,y)=(Some(panSem.Return(ValWord f)),z) ->
Ya y(strlit "msg")msg/\Yj ready f 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj ready msg 32=Word ptr) /\Ybg ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YgX process msg te/\
Yaj bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV process msg bs/\
Yf7 process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaU process bs tx msg fence first owns/\
Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(YibA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room&Ext&_).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
assert(Un:YD QG.entry_call start(lower+1))
by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeGQ input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Root Body)Name Empty Reservation Inputs C Process Tmid)
as(other&last0&TailAt&Tail0&_&_&_&Msg&Layout&_&Link&Env&Handle&Recipient&_&Wa&_).
assert(other=y).
{ apply(YMV sys other y(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body TailAt)(Yqm other)).
- exact(Yn _ _ _ _ _ _ Hit(Yqm y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(YibB input ctxt s0 k lower process mid f msg D Un Pn
(Yn _ _ _ _ _ _ Root Body)Name(proj1 Empty)Process Tmid)as(a&z0&Open&_&Links).
assert(a=y).
{ apply(YMV sys a y(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body Open)(Yqm a)).
- exact(Yn _ _ _ _ _ _ Hit(Yqm y)). }
subst a.
exact(Yib2 input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log(builder buf)fence first
D Root Hit U P ltac:(rewrite Run;exact Time)Layout Link Env Recipient
(YAL y bs tx msg fence first _ _ Cover Wa)Order Front Handle Eval Scope(Links(Yd8R process bs tx msg fence first _ Warm))). }
destruct(YeHh input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)
as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeHj sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached Yax after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\
YaU launch bs tx msg fence first(QbG.Yah
(YS bs pl rows n bo arr tx log(Qar.BuilderKeyBuffer buf)fence first)packet stop) /\Yf7 launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg/\(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YIl&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdbP sys ready launch C Scope(Yn _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_&_&_&_&Room&Ext&Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg&Height&Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End QcYi.

Module QcYj.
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
Import Qb1 QaA Q7P QaB QZ6 Qjg QhF QBA Qar QT Qah QU Qcc Qbf Qe0 Qau Qax Qaj QaM QaC QQ QcI QaL Qmb Qbv Qab Qai QbD QJ QJ7 Qpx Qcd Qac QZT Qfy QeW QcSh QgB Qaa QN Qaq Qas QG Qm1 Qaz Qxz QbO Qad Qbp QcL QcM QY QZ Qud QvI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example wrapper_ws_check:keeps_key(strlit "ws")Ynj Ybf=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YibD input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists en mid frame msg te fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ych en/\
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\YgX en msg te/\
Yj en msg 40=panSem.Word(n2w 30000000) /\YfV en msg bs/\
(exists before returned out entry,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfc before/\
Ya before(strlit "out")out/\Yl before=Yl returned/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf entry/\
reached Ybf entry Ych en/\evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU en tx world item/\Ycd en world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ytb bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->
YbF en world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(YiN9 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(wrapper&last&msg&fence&first&Site&Wrap&Exit&Time&Msg&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap0&Warm&Gaps&PrefixCache).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(YiNA wrapper bs pl rows n bo arr tx log builder msg fence first Warm)as G.
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yj wrapper msg 40=panSem.Word(n2w 30000000)).
{ refine(proj2(Ybdk start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YLH start lower M(Yae _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YH7 start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8s input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:YgX wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd7t input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:YaZ entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd7r entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:YcV en bs pl rows n bo arr tx log builder msg fence first)by(exact(YBY entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfV en msg bs)by(exact(Y0h entry en msg bs h stop Inputs Prefix(YOx entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Ws:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws")).
{ exact(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mw:code entry=Yi)wrapper_ws_check E)). }
pose proof G0 as(hp&_&_&Ptr&_&_&BT&Th&_).
pose proof(table_heap_before _ _ _ _ Prefix)as H;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame entry en h stop tx bs world item Prefix ltac:(lia)Ws Cached Pl ltac:(lia))as(Cen&Pen).
assert(PaidEn:Yj en msg 40=panSem.Word(n2w 30000000)).
{ pose proof(YOx entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)as Room.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,fence,first.
split;[exact(Yn _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact PaidEn|split;[exact ArgsEn|]]]]]].
split.
- exists(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,entry.
split;[exact I|split;[apply YaS|split;[reflexivity|exact(conj In(conj E R))]]].
- exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cen|split;[exact Pen|split;[exact Gap0|split;[exact WarmE|split;[exact Gaps|]]]]]].
intros kb LowKb;exact(YiNB entry en world item kb bs pl rows n bo arr tx log builder msg fence first h stop(YxQ world item kb bs pl rows n bo arr tx log builder msg fence first wrapper entry(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl) (PrefixCache kb LowKb))Prefix Ws).
Qed.
End QcYj.

Module QcYk.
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
Import QaA Q6U Qjg QhF QBA Qar QY QT Qah Qks QU Qcc Qax QaC QaL Qe3 Qmb Qbv Qai Qaf QJ QaV Qcd Qac QZT Qfy QeW QcYj Qfc Qaa QN Qaq Qas QG Qm1 Qaz QbO QdQ Qad Qbp QcL QcM QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynj Ych=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YibE input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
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
Yj after msg 40=panSem.Word(n2w 30000000) /\Ydc after frame msg/\YfV after msg bs/\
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
(forall kb,w2n kb+32<=w2n world ->
YbF after world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as Cs.
destruct(YibD input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en&mid&frame&msg&te&fence&first&Visit&Body&Name&Empty&Paid&Inputs&Cont&
tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap&Warm&Gaps&Prefix).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(YiNA en bs pl rows n bo arr tx log builder msg fence first Warm)as Active.
assert(U:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd8S input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P(Yn _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))
as(after&last&At&Ret&Names&Layout&Packet&Link&EmptyAfter&G&h&Fr&Handle).
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.

pose proof Active as(h0&old&fresh&Ptr&_&_&Before&After&_).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as<-.
destruct(placed_cache_frame en after h h tx bs world item Fr ltac:(lia)WsAfter Cached Pl ltac:(lia))as(Ca&Pa).
pose proof(YaO _ _ _ _ At)as T;rewrite Body,Ret in T;cbn[snd]in T.
exists en,after,last,frame,msg,te,fence,first;split;[exact Visit|split;[exact At|split;[exact Ret|split;[lia|]]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split.
{ pose proof(YOx en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)as Room.
destruct Fr as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
split;[exact(Handle fence first Warm)|split].
- exact(Y0h en after msg bs h h Inputs Fr
(YOx en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split;[exact Cont|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Ca|split;[exact Pa|split;[exact Gap|]]]].
split;[exact(YBY en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)|].
split;[exact Gaps|intros kb Low].
exact(YiNB en after world item kb bs pl rows n bo arr tx log builder msg fence first h h(Prefix kb Low)Fr WsAfter).
Qed.
End QcYk.

Module QcYl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qar QY QT QU Qcc Qan Qap QaiK QaL Qai QMH QJ QaV QeW QcYk Qaa QN QG Qba Qgn Qaz QakZ QjH.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YibF input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
w2n YG<=w2n bs ->
exists post frame rec fee,
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post/\
(exists last,evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last)) /\
YH frame/\w2n rec+104<=w2n frame/\Ypx post frame rec/\
spendable post frame+fee=30000000.
Proof.
intros D start At U P Cut Run Prior Cache Lo Sponge.
destruct(YibE input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Prior Cache Lo)
as(en&after&last&frame&msg&te&fence&first&Site&Tail&Exec&Time&Names&Layout&Packet&
Link&Env&PaidA&Handle&ArgsA&Caller&tx&log&buf&Bound&J&Buf&world&item&Work&OriginCache&
Cached&Pl&Gaps&Wa&Records&Prefix).
set(builder:=BuilderKeyBuffer buf)in*.
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YaO _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(YdbL input ctxt s0 k after frame lower D Un Pn(Yn _ _ _ _ _ _ At Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m&rec&g&Fund&Msg&Root&Zero&Left&Spill&Iff&value&Pot&Rate).
rewrite Link in Msg;injection Msg as<-;change(Yj after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as<-.
destruct(Ydh8 input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut)Layout Link Env ArgsA Wa(conj Lo Bound)Sponge Handle Exec)as(raised&finish&Exit&Normal).
destruct raised.
{ change(Ybi after frame 64<3000)in Normal;unfold Ybi in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup&Preserved&fee&F&Pay&S).
pose proof(Preserved rec Root)as Rt.
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold Ybi in*;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
destruct Exit as(post&Path&Same&Up).
destruct Layout as(Fr&_&r&Cur&Gap).
rewrite(proj1(proj2 Root))in Cur;injection Cur as<-.
exists post,frame,rec,fee.
split;[exact(Yn _ _ _ _ _ _ Child Path)|split;[now exists last|]].
split;[exact Fr|split;[exact Gap|split;[exact(YbPh finish post frame rec Same Rt)|]]].
unfold spendable,Ybi,Yj;rewrite(f_equal fst Same:memory post=memory finish);exact Balance.
Qed.
End QcYl.

Module QcYm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavr Qavq Qeh Qtc QaA QcW Qar Qap QaF Qai Qb7 QaN QjP Qaa Qac Qag QaV QaL QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qavs Qavt Qavu Qavv Qiy QcGy QbO QaM Qb5 QU QlI Qap QaF QY Qau.
Theorem YibG input ctxt s0 k sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YEt sys ->Ya sys(strlit "target")target ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
Yj s child 112=Word msg ->Yj s msg 136=Word(n2w 0) ->
(Yj s msg 168=Word(n2w 1) \/Yj s msg 104=Word target) ->
(Yj s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head/\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\(exists u,caller_path(Ykz "frame_start")Ycg u prepared s/\YjL u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YD QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeHf input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch&head&last&rv&Path&Visit&At&Drive&End&Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YeHd input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names&_).
assert(A:YF launch child)by(unfold YF;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaO _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Ycg,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(YV6 input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec&Fr&Cur&Floor&Gap).
rewrite Names in Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:YjL launch child).
{ refine(YeHg s launch child rec msg target(YP _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Miss target Target launch(Yn _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(Ytu child Fr)as(H&_);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(Yn _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End QcYm.

Module QcYn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavr Qavq Qeh Qtc QaA QcW Qar Qap QaF Qai Qb7 QaN QjP Qaa Qac Qag QaV QaL QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qavs Qavt Qavu Qavv Qiy Q4x QbO QaM Qb5 QU QlI Qap QaF QY Qau Qavx Qavy QcYm QcGy QVA Qcc QbV Qbv Qfc Qacd Qacc QDQ QavN QaA Qad Qaw0 Qaw1 Q0f Qtc.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YibH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YEt sys ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=QbG.Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
YaU head bs tx msg fence first owns/\Yf7 head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(Ykz "frame_start")Ycg u prepared ready/\YjL u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeHi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeHj sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached Yax after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\
YaU launch bs tx msg fence first(QbG.Yah
(YS bs pl rows n bo arr tx log(Qar.BuilderKeyBuffer buf)fence first)packet stop) /\Yf7 launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg/\(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YIl&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdbP sys ready launch C Scope(Yn _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as<- <-.
pose proof G as(h&os&fs&ws&_&_&Max&BsEnd&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yj ready msg 168=Word(n2w 1) \/Yj ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yj ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(YibG input ctxt s0 k sys ready t child lower msg target D(Yn _ _ _ _ _ _ Out Sys)Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))
as(head&z&ret&Head&Drive&Back& (launch&Path&Quiet) &Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YD QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=QbG.Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeHl input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&actual&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(launch=u)by(exact(YYB _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YWM sys actual head C(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ Visit Site))(Yn _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End QcYn.

Module QcYo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb8D QVS Qbd QRS QbR Qar QkI Qem QYV QcF QY QT QU QbG QZ Qcl Qb4G QQ QwK Qbs QcJ QcGE Qb8O Qb3H Qn6 QaI Qaq Qas QfZ QaQ Qad Qa5 Qbt QaW Qcp Qb3g.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
 
Theorem YibI(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf2m s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp/\Yx row=dst/\YaP t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf2p s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf2n s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YetT s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&_&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yx item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YTY t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf37 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yx item))in Same;congruence.
+unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycw parts records zones packet(w2n stop-w2n packet) ->
Ycw more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer3 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.

Lemma YibJ {F}(en fin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64) (owns:word 64->N->Prop)tab key rv:
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped en ->Ybs en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) ->
undo_key en tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists old,Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Ybs fin bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Proof.
intros Cover M Init(off&I&Slot)Undo T K[Delete|(old&V&Put)];
destruct(YWa off I)as(spec&Tin&Mut&Eq);rewrite<-Eq in Slot.
- destruct(Yhps en fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns spec tab rv
(fun b len B=>Cover b len(or_introl B)) (proj1 Init)(proj2 Init)Tin Mut Slot M T Delete)
as(G&C&_);[|exact(conj G C)].
intros _ hp row H((_&Field) &_)Ready.
exact(proj2(proj1(Yf2l en tab key hp row Undo H ltac:(congruence)Ready))).
- exact(proj1(proj2(YibI false en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key old rv owns
Cover M Init Tin Mut(Yf2o en tab key Undo)Slot T K V Put))).
Qed.
End QcYo.

Module QcYp.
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
Import QaA Qgd Qb4H Qqp Qb8D QVS Qar QY QU QAZ Qxs Qth QkU Qd5 QQ Qb4C Qac Qb8U QCo Qb8X Qb8Y Qb8c QJO QaR QN Qas Qad Qct QT QzR QiH Qkk QlP Qaq Qa3 Qib Qb6 Qb8F Qb8d QaC Qb8e QcYo QcJ QiI QbG Qbp QtN QiC QaQ Qb4D.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Let Cat:=fun x:state 64 F=>Yl8 x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).

Definition YibK(w:state 64 F)prior:=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yf1 prior tab ->Yue en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->
List.In r items ->Yx r=tab ->undo_key en tab key ->
mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Cat fin.

Theorem YibL(w u:state 64 F)address prior wv:
let builder:=BuilderKeyBuffer buf in
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped w ->Yaw w ->Reg w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->YibK w prior ->Reg u.
Proof.
intros builder Cover Room Mw Links Init LiveW Guard Nz B Inner.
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
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YQP(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YCA w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yx q));unfold sourceBase in Low;lia. }
pose proof(Yf3P w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(ExtEn:Yue en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top&Alt&Max&_).
assert(Eq:top=h)by(unfold Yo in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(YqN en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G&Ne).
exact(conj(YetW w en _ _ _ Mem Dom Byte G)Ne). }
assert(RegEn:Reg en).
{ refine(YgG w en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ h h
Mw Init(Cover _ _(or_intror(conj eq_refl eq_refl)))Room _ _ _).
- constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem].
- rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
apply(Yf9 fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrU).
destruct Target as(h0&row&Hp&Addr&Row&Zone&Which).
assert(Undo:undo_key en tab key)by(exists h0,row;auto).
assert(Write:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(_&Ev)|(_&Ev&Value)];[now left|right;split;[|exact Ev]].
unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
destruct Which as[Slot|(Registered&_)].
- refine(YibJ en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns tab key rv
Cover Men RegEn Slot Undo T K _).
destruct Write as[Del|Put];[now left|right;now exists old].
- destruct(Cv tab Registered)as(r&Ir&E).
split.
+pose proof(Yf3u w u bs pl rows n bo arr tx log buf address msg fence first prior wv)as Move.
exact(Ya1 u fin bs tx msg fence first(eq_sym FrU)owns
(proj1(proj2(Move Mw Links LiveW Guard Nz B))owns(proj1 Init))).
+exact(Inner count en fin tab key old rv Lw r Count FrEn Registered ExtEn Ir E Undo Men RegEn T K Write).
Qed.

Import Qb8g Qxw QSD QdC Qds Qjh.
Theorem YibM(en last:state 64 F)address prior:
let builder:=BuilderKeyBuffer buf in
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
Yrl en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->Reg en ->
(forall w,witer journal_guard journal_body en w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YibK w prior) ->
Reg last.
Proof.
intros builder Cover Room M Links Bounds(rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W Init Inner.
pose proof Bounds as(Before&After&Bo&Arr&_).
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&RegBounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(RegBounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact Init.
- assert(Live0:YrL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ exists rn,prior,L;exact(conj N(conj Cap(conj Dir(conj Hist(conj Rt(conj O(conj Ext Cv))))))). }
destruct(YKS en w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live0 Wi)as(Mw&Lw&_).
pose proof(YetO en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
exact(YibL w u address prior wv Cover Room Mw Lw IH Live Guard Nz B(Inner w Wi Live)).
Qed.

Import Qd1 Qia Qgd.
Definition YibN(a ep:state 64 F) :=
forall e last,
Yl e=Yl a ->Yl ep=Yl last ->
witer journal_guard journal_body e last ->
exists address prior,
Yrl e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\
forall w,witer journal_guard journal_body e w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YibK w prior.

Theorem YibO(a ep:state 64 F)frames:
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
YibN a ep ->Reg a ->Reg ep.
Proof.
intros Cover Room Ma Links Bounds Head Epi Replay Init.
destruct(Y9k a ep(proj1 Ma)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(Yf9 a ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq Init). }
destruct(Replay e last Fe Fl W)as(address&prior&Live&Steps).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
apply(Yf9 last ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl).
exact(YibM e last address prior Cover Room Me(Yce a e Fe Links)Bounds
Live W(Yf9 a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Init)Steps).
Qed.
End Journal.
End QcYp.

Module QcYq.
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
Import Qdf QaA Qfn QVS QbR Qar Qje Qhv QT Qa3 QU QdV QAZ Qxs QiC QtN QkU QQ QwK QbKF Qac QcYp Qb8X Qb8Y QOK QcJ Qkk Qoh Qjh QaR QN Qaq Qas Qad Qa5 Qem QmQ QIP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
 
Definition YibP {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling:=
YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycw parts records zones packet bytes/\
Y4J s hp dir parts records zones ceiling).

Theorem YibQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes ceiling:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
mapped s ->Y7 s bs tx msg fence first base ->
YibP s bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
Yf3d s t bs tx base ->
(forall hp parts records zones index,Yo s hp ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->
YcM s hp dir parts records zones ->
Y4J s hp dir parts records zones ceiling ->
forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
forall x,YB b len x ->memory t x=memory s x) ->
Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros base M(h&os&fs&ws&Lay)Cat Dom Byte Accounts Index Peer Keep.
refine(Yfqh s t bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Cat Dom Byte Index _).
intros hp parts records zones old fresh index Hp Name Ready Sep Away Block Dir Regions Tx Rows Safe(Protected&Reads).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Bo&To&_&Group&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(Ob:old=os).
{ apply(Yvr s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Yvr s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(Peer hp old fresh Hp Block Tx
(YAR s hp base _ _(fun r I=>in_or_app _ _ _(or_introl I))Group))as(top&Pt&Grow&Words).
specialize(Keep hp parts records zones index Hp Name Ready Dir Reads).
exists top,parts,records,zones;split;[exact Grow|split;[apply Y2J|split]].
- refine(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Accounts _).
intros b len Seg;exact(Keep b len(or_introl Seg)).
- split;[|exact Protected].
intros b len x[(-> & ->)|[(-> & ->)|(r& [->|I] &Seg)]]Within.
+apply(Words bs 80 x);[left;unfold base;left;left;left;auto|exact Within].
+apply(Words tx 72 x);[left;unfold base;left;right;auto|exact Within].
+exact(Keep b len(or_intror Seg)x Within).
+exact(Words b len x(or_intror(ex_intro _ r(conj I Seg)))Within).
Qed.

Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).

Definition YibR(w:state 64 F)prior:=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yf1 prior tab ->Yue en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->
List.In r items ->Yx r=tab ->undo_key en tab key ->
mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
YibP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tab).

Theorem YibS w prior:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YibR w prior ->
YibK bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w prior.
Proof.
intros Cover BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run.
pose proof(BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run)as Bounded.
pose proof(Yej en bs tx msg fence first _ owns(proj1 Init)Cover)as R.
pose proof R as(h&os&fs&ws&Lay).
pose proof Lay as(H&Al&Lim&_).
destruct(YCA en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items r Ext I h os fs ws Lay)as(Ready&_).
assert(Arg:Ya en(strlit "t")(Yx r))by(now rewrite Addr).
assert(Names:forall k,k=strlit "bal_accounts" \/k=Yag false ->
FLOOKUP(globals fin)k=FLOOKUP(globals en)k).
{ intros k Cases;destruct Run as[Del|(_&Put)].
- exact(YbG k _(Ybx k 10)(Yh guestFn_htab_del)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Del).
- exact(YbG k _(Ybx k 10)(Yh guestFn_htab_set)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Put). }
assert(Inv:memaddrs fin=memaddrs en/\be fin=be en).
{ destruct Run as[Ev|(_&Ev)];destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_);auto. }
refine(YibQ en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ _ M R Bounded
(proj1 Inv)(proj2 Inv)(Names _(or_introl eq_refl))(Names _(or_intror eq_refl))_ _).
- destruct Run as[Del|(V&Put)].
+refine(Yf3h en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_intror eq_refl)_ Del).
exists items,r;split;[exact Ext|split;[exact I|split;[exact Arg|intro Bad;discriminate Bad]]].
+refine(Yf3h en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_introl eq_refl)_ Put).
exists items,r;exact(conj Ext(conj I(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
- intros hp parts records zones index Hp Name Live Dir(Pieces&Index)b len Part x Cell.
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(Gap:Yav(fun d k=>Yeo en hp dir parts records zones d k \/YZ index d k)r).
{ intros d k c size P Target;left.
pose proof(Yre en hp r c size Ready Target)as Start.
rewrite Addr in Start;apply N.le_trans with(w2n tab);[|exact Start].
destruct P as[D|J];[exact(Pieces d k D)|exact(Index index Name Live d k J)]. }
destruct Run as[Del|(V&Put)].
+apply(YvG en fin r hp rv Ready(proj1 M)Arg Del).
intros(c&size&Target&Within).
pose proof(Gap b len c size Part Target);unfold YU in*;unfold YB in*;lia.
+assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Part as[Piece|Seg];[exact(Ync en hp dir parts records zones Dir b len Piece)|].
destruct Live as(L&W&Wide&Content);exact(Yha _ _ _ _ _ _ Content L Wide b len Seg). }
destruct Fit as(Low&Width&Bound).
exact(Ykj en fin hp r key old rv Ready Hp Lim M Arg K V Put b len x Low Width Bound
(proj1(Yfg _ r)Gap b len Part)Cell).
Qed.
Definition YibT(a ep:state 64 F) :=
forall e last,
Yl e=Yl a ->Yl ep=Yl last ->
witer journal_guard journal_body e last ->
exists address prior,
Yrl e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\
forall w,witer journal_guard journal_body e w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YibR w prior.

Lemma YibU a ep:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YibT a ep ->
YibN bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Cover Sep e last Start End Run.
destruct(Sep e last Start End Run)as(address&prior&Seed&Steps).
exists address,prior;split;[exact Seed|intros w Prefix Live].
exact(YibS w prior Cover(Steps w Prefix Live)).
Qed.
End Journal.
End QcYq.

Module QWT.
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
Import Qdf Qem QmQ QdV QyQ QOn QcYq QH7 Qrx Qb7a QN Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YibV(s:state 64 HostMemory.HostMemory)hp dir parts records zones(fence:word 64):
YcM s hp dir parts records zones ->
Y4J s hp dir parts records zones(w2n fence) ->
YQt s dir fence(dimword 64) ->
let rs:=Ys1 s hp dir in
let zs:=YhcT zones fence(dimword 64)in
YcM s hp dir parts rs zs/\
Y4J s hp dir parts rs zs(w2n fence) /\
(forall ad k p len,rs ad ->zs ad k p len ->w2n p+len<=w2n fence) /\
forall c k,Ycw parts records zones c k ->Ycw parts rs zs c k.
Proof.
intros D(Read&Ix)Gap rs zs.
pose proof(YhcX s dir fence(dimword 64)Gap hp(proj1 D))as Buff.
assert(Low:forall c k,Yeo s hp dir parts rs zones c k ->w2n c+k<=w2n fence).
{ intros c k J;exact(Read c k(YGL _ _ _ _ _ _ _ _ _ _ D J)). }
destruct(YKM _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
split.
- refine(conj H(conj Name(conj Base(conj Bounds(conj Index _))))).
destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|left;apply Low;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*Yw0 k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;auto.
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[exact Old|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YU in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&V&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YU in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Fit ad k b m A J);lia.
- split;[exact(conj Low Ix)|split].
+intros ad k p len A(_&Clear);unfold YU in Clear;pose proof(w2n_lt p);lia.
+intros c n(Cover&Ad&Zone);split;[exact Cover|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&V&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YU in*;lia.
Qed.

Theorem YibW(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:
YibP s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n fence) ->
YQt s dir fence(dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (_&Reads) &IX)Gap.
destruct(YibV s hp dir parts records zones fence D Reads Gap)as(New&Limit&Small&Ret).
exists hp,parts,(Ys1 s hp dir),(YhcT zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
End QWT.

Module QcYr.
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
Import Qdf Qem QmQ QdV QyQ QOn QcYq QH7 Qrx Qb7a QN Qaq QWT QcJ Qyk QaR QeH QmF QcW Qtc Qas QiC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YibX(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:
Yf7 s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n fence<=w2n packet ->
YQt s dir fence(dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(YeFY s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)Catalog)as(hp&parts&records&zones&old&fresh&index&H&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
assert(IX:forall b len,YZ index b len ->YU b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
destruct(YibV s hp dir parts records zones fence D Reads Gap)as(New&Limit&Small&Ret).
exists hp,parts,(Ys1 s hp dir),(YhcT zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.

Theorem YibY(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
YQt s dir tx(dimword 64) ->Ybz s msg ->
Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room(h&ps&rs&zs&D&Gap) (A&K).
pose proof M as(_&_&_&_&_&_&_&_&Tf&Fm&_).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:YQt s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold YU in*;left;pose proof(w2n_lt b);lia. }
pose proof(YibX s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(Yf0o s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(YBM s bs tx msg fence first owns M)Own Fit Bounded A K)
as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&_) &IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End QcYr.

Module QcYs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaX Qbe QbB Qa4 Qcm Qiv QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

 
Section Forward.
Context {F:Type}(Live:state 64 F->Prop).
Inductive live_path:state 64 F->state 64 F->Prop:=
|done_path a:live_path a a
|more_path a b c:evaluate(YV,dec_clock a)=(None,b) ->
Live a ->(Yao Yar b=true ->Live b) ->live_path b c ->live_path a c.

Lemma YibZ head y:live_history Live head y ->live_path(Yc4 head)y.
Proof.
intros H;induction H as[|a b H P _ _ Step A B];[constructor|].
clear H;induction P as[|x m n St Lx Lm Path IH].
- exact(more_path _ _ _ Step A B(done_path _)).
- exact(more_path _ _ _ St Lx Lm(IH Step A)).
Qed.

Lemma Yiba head x:QbB.driver_prefix head x ->
forall y,live_history Live head y ->clock y<clock x ->live_path x y.
Proof.
intros Past;induction Past as[|a b P IH On Step];intros y H Lt.
- exact(YibZ head y H).
- destruct(Qcm.YeQ a On)as(w&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(IH y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as<-;exact Tail.
Qed.

Lemma Yibb head x y:
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
live_history Live head y ->Live x/\Live y.
Proof.
intros P On Step Again H.
destruct(Qcm.YeQ x On)as(w&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock y<=clock x-1)in Less.
pose proof(Yiba head x P y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as<-;exact(conj A(B Again)).
Qed.
End Forward.
End QcYs.

Module QrG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcM Qbld Ql3 Qax QaX Qbe Qcs QbN QcG QcO QbB Qa4 QaL Qft QfO Qao QJ QcTl QpL QaS Qfc Qaa QN Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yibc(p:prog 64):bool:=
match p with
|While(Cmp NotEqual(Var Local k) (Const _))_=>bool_decide(k=strlit "go")
|_=>false end.

Local Example history_loop_checks:
forallb(YaG Yibc writer_family)(functions guestAst)=true/\
YjS[]Yax=true/\YhI Yax=true/\
excludes_site YlQ Yl2 Yax=true/\Yibc Yca=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yibd {F}(s head x:state 64 F)low:
code s=Yi ->YaJ low(globals s) ->reached Yax s driver head ->
QbB.driver_prefix head x ->YaJ low(globals x).
Proof.
intros Code Init At Pr.
destruct history_loop_checks as(Table&Marks&Pure&NoInit&Mark).
assert(NoReset:forall p z a,reached Yax s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ym9 Yax s low Code NoReset Yibc Table Marks Pure Init
Yca x(Yn _ _ _ _ _ _ At(Yck head x Pr))Mark).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y5h(head:S)lower:Prop:=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<clock y ->
forall hp ws item next,Yo x hp ->YaC x ws item ->YaC y ws next ->
Y6W x y ws(Yx item) ->YpA hp item next.

Lemma Yibe(s head:S)lower(packet:word 64):
code s=Yi ->YaJ(w2n packet+96)(globals s) ->
reached Yax s driver head ->Y5h head lower ->YiPm head lower packet.
Proof.
intros Code Init At Carry x y Pr On Step Again Lt hp ws item next H Old New Change.
split;[|exact(Carry x y Pr On Step Again Lt hp ws item next H Old New Change)].
destruct(Yibd s head x _ Code Init At Pr)as(h&Ptr&Bound&_).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exact Bound.
Qed.
End QrG.

Module QcYt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QkN QcM Qbld QY Qfb Qb3 QaJ QZ Qc4 QaX Qbe Qb4 Qak QcO QbB Qa4 QQ QaL QbP Qcm Qab QaE Qcu QnH QJ Qac QrG QpL Qaa QN Qas QG Qat Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yibf(x y:S)hp ws item base:
Yo x hp ->YaC x ws item ->base<=w2n ws ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
~Y6W x y ws(Yx item).
Proof.
intros Hp(h&Ptr&_&_&Low&Ready)Start Keep.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
pose proof Ready as(_&_&_&Room&_).
pose proof(YkU x hp ws item Low Ready(Yx item)88
(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&Bound).
pose proof(w2n_lt hp).
intros[Diff|(i&J&Diff)];apply Diff;unfold Yj;apply Keep.
- rewrite Yq by lia;lia.
- rewrite Yq by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite Yq by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite Yq by lia;lia.
Qed.

Definition Yibg(start head:S)lower:Prop:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<clock y ->
source_work YI YV(dec_clock x)=Some j ->
YSI start x ->
forall hp ws item next,Yo x hp ->YaC x ws item ->YaC y ws next ->
Y6W x y ws(Yx item) ->
let Goal:=YpA hp item next in
(YbS(dec_clock x)y j ->Goal) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->Goal).

Theorem Yibh(start head:S)lower:
mapped start ->reached QG.entry_call start driver head ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
YSI start x) ->
Yibg start head lower ->Y5h head lower.
Proof.
intros M At Heads Cases x y Past Enabled Run On Time hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past Enabled ltac:(lia))as Head.
destruct(Qcm.YeQ x Enabled)as(w&Guard&NZ&Cl).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaN YI YV(dec_clock x))as(j&W).
destruct(Cases x y j Past Enabled Run On Time W Head hp ws item next Hp Old New Change)as(Clean&Other).
destruct(classic(YbS(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(YnJ _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(YlR _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
apply(Other pc u op NC Pc Site Fetch Call End).
intros Price.
destruct Head as(ev&rec&tail&root&stack&Exec&Nest&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl Exec)as Ea.
pose proof Old as(h&Ptr&_&Hi&_).
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YFu a u ev rec hp op Price Fetch(path_mapped _ _ _ _ M Site)
Fe(YcD a ev rec Ea)Gap(proj1 Ea)Hp Hi Call)as(_&_&Keep).
refine(Yibf x y hp ws item 0 Hp Old(N.le_0_l _)_ Change).
intros addr _ Fit;rewrite(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u).
exact(Keep addr Fit).
Qed.
End QcYt.

Module QcYu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcM QfJ Qbld Qau Qan QaJ Qc4 QaX Qbe Qb4 Qak Qaj QcO QaC QbB Qa4 QQ QaL Qai Qcz QaE Qcu QJ Qac QrG QcYt Qie QpL QcVE Qaa QN Qas QG Qat Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yibi(start head:S)lower bs pl rows n bo arr tx log buf msg fence first:Prop:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<clock y ->
source_work YI YV(dec_clock x)=Some j ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
forall hp ws item next,Yo x hp ->YaC x ws item ->YaC y ws next ->
Y6W x y ws(Yx item) ->
let Goal:=YpA hp item next in
(YbS(dec_clock x)y j ->Goal) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->~YiUO a op ->Goal).

Theorem Yibj input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x) ->
Yibi start head lower bs pl rows n bo arr tx log buf msg fence first ->
Y5h head lower.
Proof.
intros D start At U P Front Before After Heads Cases.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
apply(Yibh start head lower M At).
- intros x Past On Lt;exact(proj1(proj1(Heads x Past On Lt))).
- intros x y j Past On Run Next Low W _ hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past On ltac:(lia))as Inv.
destruct(Cases x y j Past On Run Next Low W Inv hp ws item next Hp Old New Change)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(YiUO a op))as[Placed|R];[|exact(Other pc u op NC Pc Site Fetch Call End No R)].
destruct(YiUP a op Placed)as(Kind&Buffer).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj1(YiUM input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Inv))as(w&q&A&B).
destruct(live_cache_unique x ws item w q Old A)as(E&F);subst w q.
destruct(live_cache_unique y ws item ws next B New)as(_&Eq);subst next.
intros b len _ _ _ Gap;exact Gap.
Qed.
End QcYu.

Module QcYv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcM QfY Qbld QY QaJ Qc4 QaX Qbe Qb4 Qak QcO QbB Qa4 QQ QaL Qcm Qab QaE Qcu QnH QJ Qac QcYs QcYu Qov Qiv Q0o Qie QpL QcVE Qtx QN Qas QG Qat Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yrk start bs pl rows n bo arr tx log buf msg fence first.

Definition Yibk(x y:S):=
YhP bs pl rows n bo arr tx log buf msg fence first y/\
(lower<clock y ->forall hp ws item next,Yo x hp ->YaC x ws item ->YaC y ws next ->
Y6W x y ws(Yx item) ->YpA hp item next).

Definition Yibl(Live:S->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbS(dec_clock x)y j ->Yibk x y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->reached driver head YA a ->List.In(w2n op)Yfw ->Yibk x y).

Lemma Yibm(Live:S->Prop):
mapped start ->Ykb head lower Live ->
YiUT head(lower+1)Live ->
Yibl Live ->
YiUQ start head lower bs pl rows n bo arr tx log buf msg fence first Live/\
( (forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
live_history Live head x) ->
Yibi start head lower bs pl rows n bo arr tx log buf msg fence first).
Proof.
intros M Fuel Buff Writers.
assert(H:forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbS(dec_clock x)y j ->Yibk x y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->~YiUO a op ->Yibk x y)).
{ intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
destruct(Qcm.YeQ x On)as(_&_&_&Pos).
assert(Time:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head YA a)
by exact(YlR _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(Yi31 a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiUO.
+now left.
+right;now left.
+right;right;now left.
+right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YGa start a x(proj1 M)Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
}
split.
- intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(H x y j Past On Run Next Low W Lx History Ly Old Diff)as(End&Call).
split;[intro C;exact(proj1(End C))|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj1(Call pc u op NC Pc Site Fetch Exec Back No Rest)).
- intros Ready x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y(prefix_next _ _ _ Past On Run)Next Low)as Hy.
destruct(Yibb Live head x y Past On Run Next Hy)as(Lx&Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:Yl y<>Yl x).
{ intro E;revert Change;unfold Y6W,Yj.
rewrite(f_equal(@memory 64 HostMemory.HostMemory)E:memory y=memory x).
intros[N|(? &_&N)];exact(N eq_refl). }
destruct(H x y j Past On Run Next ltac:(lia)W Lx(Ready x Past On ltac:(lia))Ly Old Diff)as(End&Call).
split;[intro C;exact(proj2(End C)Low hp ws item next Hp X Y Change)|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj2(Call pc u op NC Pc Site Fetch Exec Back No Rest)Low hp ws item next Hp X Y Change).
Qed.
End Joint.
End QcYv.

Module QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qan Qbe QaC QbB Qa4 QQ QaL Qcm Qai QJ QcYs QrG QcYu QcYv Qov Qiv Qie Qtx QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yibn(Live:S->Prop)head last:
live_history Live head last ->
forall x,QbB.driver_prefix head x ->clock last<=clock x ->
live_history Live head x.
Proof.
intros Past x Prefix;induction Prefix as[|a b P IH On Step];intro Time;[constructor|].
destruct(Qcm.YeQ a On)as(w&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(Yiba Live head a P last Past ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as<-.
exact(history_next Live head a b(IH ltac:(lia))P On Step A B).
Qed.

Theorem Yibo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ykb head lower Live ->YiUT head(lower+1)Live ->
Yibl start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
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
- refine(proj2(Yibm start head cut bs pl rows n bo arr tx log buf msg fence first Live M _ _ _)Ready).
+intros x Pr On T;exact(Fuel x Pr On ltac:(lia)).
+intros x Pr On T;exact(Buff x Pr On ltac:(lia)).
+intros x y j Pr On Run Next Low W Lx H Ly Old Diff.
destruct(Writers x y j Pr On Run Next ltac:(lia)W Lx H Ly Old Diff)as(End&Call).
assert(Lift:Yibk lower bs pl rows n bo arr tx log buf msg fence first x y ->
Yibk cut bs pl rows n bo arr tx log buf msg fence first x y).
{ intros(C&Rel);split;[exact C|intro T;apply Rel;lia]. }
split;[intro Cleanup;exact(Lift(End Cleanup))|].
intros pc u op a NC Pc Visit Fetch Eval Eq No Here Byte.
exact(Lift(Call pc u op NC Pc Visit Fetch Eval Eq No Here Byte)).
Qed.
End QuV.

Module Qm7.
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
Import Qir QcM Qbm6 Qbld Qah QaX Qbe QcO QbB Qa4 QQ Qab QpL QN Qaq Qas Qad QuV QrG Qmq Qiv Qia Qac Qcm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition Ygj(sel:word 64->N->Prop) (s:S):=
forall ws item,YaC s ws item ->forall p len,sel p len ->
forall c k,YZ item c k ->YU p len c k.

Lemma Yibp sel(x y:S):Yl y=Yl x ->
Ygj sel x ->Ygj sel y.
Proof.
intros E H ws item L;apply(H ws item).
change(YaC(Yl x)ws item);rewrite<-E;exact L.
Qed.

Theorem Yibq head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)sel:
mapped head ->
(forall a,YdD Live head a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall last,live_history Live head last ->lower<clock last ->Y5h head(clock last-1)) ->
Ygj sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->
forall a,YdD Live head a lower ->Ygj sel a.
Proof.
intros M Stored Move Seed Bounds a(x&Prefix&On&Time&Eq&Hist).
apply(Yibp sel x a Eq).
clear a Eq.
induction Hist as[|a b P IH Past Enabled Step La Lb].
- exact(Yibp sel head(Yc4 head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock b<=clock a-1)in Le.
specialize(IH Past Enabled ltac:(lia)).
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Past Enabled Step La Lb).
assert(Origin:YdD Live head a lower).
{ exists a;split;[exact Past|split;[exact Enabled|split;[lia|exact(conj eq_refl P)]]]. }
destruct(Stored a Origin)as(frames& (ws&item&_&_&Cache&Tables) &_).
intros w next New p len Sel c k Seg.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Yck head a Past))as Ma.
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YV,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y6W a b ws(Yx item)))as[Change|Same].
+pose proof(Move b Hb ltac:(lia)a b Past Enabled Step On ltac:(lia)hp ws item next Ptr Cache New Change)as Carry.
destruct Tables as(h&_&_&_&H&_&_&_&TF&FM&MF&FH&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Bounds p len Sel)as(Lo&Size&End).
exact(Carry p len Lo ltac:(lia)ltac:(lia)(IH ws item Cache p len Sel)c k Seg).
+pose proof(YgxE a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache p len Sel c k Seg).
Qed.
End Qm7.

Module QYs.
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
Import Qdf QaA Qfn QVS QbR Qar Qje Qhv QT Qa3 QU QdV QAZ Qxs QiC QtN QkU QQ QwK QbKF Qac QcYp Qb8X Qb8Y QOK QcJ Qkk Qoh Qjh QaR QN Qaq Qas Qad Qa5 Qem QmQ QIP QfT QbA Qd7 QcJg QmF QaI QkX QdC Qaz Qae Qj5 QkP QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Lemma Yibr:
Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
YyI s dir(w2n tx) ->Ybz s msg ->w2n arr+128<=floor ->
exists hp parts records zones index,
let read:=fun b len=>Yeo s hp dir parts records zones b len \/YZ index b len in
Yo s hp/\w2n hp<=w2n Yz/\
Yqw s dir(w2n tx)parts records zones index/\
Y7 s bs tx msg fence first(fun b len=>owns b len \/read b len) /\
forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx.
Proof.
intros(Rt&Reg)Limit(Aa&Ak)Low.
destruct(YhbJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _
Reg Limit(N.le_refl _))
as(hp&parts&records&zones&old&fresh&index&Hp&Dir&Block&Tx&Rows&_&Safe&
Name&_&Start&Ready&Apart&_&_&Floor&_&_& (_&Reads) &_).
destruct Rt as(h&os&fs&ws&H&Al&Max&BT&TF&FM&MF&FH&B&T&Bo&To&Warm&Group&ND&Bounds).
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(Yvr s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Yvr s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>Yeo s hp dir parts records zones b len \/YZ index b len).
pose proof Dir as(_&_&_&_&_&Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx).
{ intros b len[P|I];split.
- exact(N.le_trans _ _ _ Low(YuU s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(Yda s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj(ex_intro _ hp(conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|Piece]Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+destruct Piece as[P|Idx].
*destruct(Safe r Peer c k Seg)as(Cover&Records&Zones).
exact(YBW s hp dir parts records zones c k Lists Cover Records Zones b len P).
*destruct(Apart c k b len(or_intror(or_intror(ex_intro _ r(conj Peer Seg))))Idx);unfold YU;auto.
+pose proof(YH8 s msg ws Warm Aa Ak r Hot).
pose proof(Yre s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len[Owner|[P|I]].
+exact(Bounds b len Owner).
+exact(Ync s hp dir parts records zones Dir b len P).
+destruct Ready as(Base&_&Wide&Table);exact(Yha _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.

Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition Y3M(x:state 64 F):=
exists hp parts records zones index,
let read:=fun b len=>Yeo x hp dir parts records zones b len \/YZ index b len in
Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
Y7 x bs tx msg fence first read/\
forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx.




 


End Carried.
End QYs.

Module QlD.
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
Import Qdf QaA Qfn QVS QbR Qar Qje Qhv QT Qa3 QU QdV QAZ Qxs QiC QtN QkU QQ QwK QbKF Qac QcYp Qb8X Qb8Y QOK QcJ Qkk Qoh Qjh QaR QN Qaq Qas Qad Qa5 Qem QmQ QIP QfT QbA Qd7 QcJg QmF QaI QkX QdC Qaz Qae Qj5 QkP QaC Qb9 Qcj Qkp QYs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition Ye3(s:state 64 F):=
exists hp parts records zones index,Yo s hp/\
Yqw s dir ceiling parts records zones index/\
forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
owns b len/\lo<=w2n b/\w2n b+len<=ceiling.

Lemma Y4S s:Ye3 s ->YyI s dir ceiling.
Proof.
intros(hp&parts&records&zones&index&H&Seed&_).
exact(YhbK s dir ceiling parts records zones index Seed).
Qed.

Lemma Ynv s t:Yl t=Yl s ->Ye3 s ->Ye3 t.
Proof.
intros E(hp&parts&records&zones&index&H& (h&Dir&Reads&Name&Ready) &Sub).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl t)hp);now rewrite E|split].
- exists h;split;[exact(Yt1 s t h dir parts records zones E Dir)|].
change(Y4J(Yl t)h dir parts records zones ceiling/\
FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx index)) /\
YaB(Yl t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(Yeo(Yl s)hp dir parts records zones b len \/YZ index b len).
now rewrite<-E.
Qed.

Lemma covered_step(s t:state 64 F)hp top parts records zones index:
Ye3 s ->
Yqw s dir ceiling parts records zones index ->mapped s ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
forall a,YB b len a ->memory t a=memory s a) ->
Ye3 t.
Proof.
intros(h&ps&rs&zs&ix&Ptr& (m&Old&Limit&Id&Live) &Span)
(n&Dir&Reads&Name&Ready)M H P Grow Dom Byte A I Keep.
assert(U:forall u,Yo s u ->u=hp)by(intros u Hu;unfold Yo in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;pose proof(U n(proj1 Dir))as ->.
assert(ix=index).
{ refine(Ya7 s hp hp ix index(YaQ _ _ _ Live)
(YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v/\records v).
pose proof(YhbH s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,Yeo s hp dir ps common zs b len ->
Yeo s hp dir ps rs zs b len/\Yeo s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] &N)|(v&k& [L _] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto.
- apply(Ywn s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto. }
assert(Seen:Yqw s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,Yeo s hp dir ps common zs b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(YOo s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len[Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len[Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(Ywn s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.

Lemma Yibs {F}(s:state 64 F)bs arr tx msg fence first dir owns:
Y7 s bs tx msg fence first owns ->
Ye3 dir(w2n arr+128) (w2n tx)owns s ->
Y3M bs arr tx msg fence first dir s.
Proof.
intros R(hp&parts&records&zones&index&H&Frozen&Span).
pose proof R as(h&_&_&_&Ptr&_&Max&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj(Yej s bs tx msg fence first _ _ R _)_)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End QlD.

Module QYt.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qm7 QfT QlD QN Qaq Qas Qad Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QnJ.

Definition Yibt(s:S)ceiling(owns:word 64->N->Prop)b len:=
owns b len/\w2n b+len<=ceiling/\
forall ws item,YaC s ws item ->forall c k,YZ item c k ->YU b len c k.

Lemma Yibu s ceiling owns:Ygj(Yibt s ceiling owns)s.
Proof. intros ws item L b len(_&_&Clear);exact(Clear ws item L). Qed.

 
Theorem Yibv s dir lo ceiling owns:
Ye3 dir lo ceiling owns s ->YJT s dir ->
Ye3 dir lo ceiling(Yibt s ceiling owns)s.
Proof.
intros(h&ps&rs&zs&ix&Ptr& (m&Old&Limit&Id&Live) &Span)
(hp&parts&records&zones&index&Dir&Name&Ready&Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,Yo s u ->u=hp)by(intros u Hu;unfold Yo in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;
assert(ix=index).
{ refine(Ya7 s hp hp ix index(YaQ _ _ _ Live)
(YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v/\records v).
pose proof(YhbH s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,Yeo s hp dir ps common zs b len ->
Yeo s hp dir ps rs zs b len/\Yeo s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] &N)|(v&k& [L _] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto.
- apply(Ywn s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto. }
assert(Seen:Yqw s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:Yeo s hp dir ps rs zs b len \/YZ index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own&Lo&End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End QYt.

Module QcYw.
Import QnJ.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qm7 QfT QlD QN Qaq Qas Qad Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QYt QfJ QmQ QQ QbA QcL.

 
Lemma Yibw(s t:S)dir hp top parts records zones index ws item:
YJT s dir ->YaC s ws item ->YaC t ws item ->
YcM s hp dir parts records zones ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
forall a,YB b len a ->memory t a=memory s a) ->
YJT t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(YeFV _ _ _ _ _ _ _ Dir(N.le_refl _))as Limit.
assert(Fz:Yqw s dir(w2n hp)parts records zones index).
{ exists hp;auto. }
assert(Any:Ye3 dir 0(w2n hp) (fun _ _=>True)s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(Yibv s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)
as(h&ps&rs&zs&ix&P& (m&D&L&N&R) &Span).
pose proof(proj1 D)as Q;unfold Yo in P,Q;rewrite P in Q;injection Q as<-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Yibu s(w2n hp) (fun _ _=>True)ws item Before b len(proj1(Span b len Piece))).
Qed.
End QcYw.

Module Q84.
Import Qq8 Qac QnJ.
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
Import Qdf QcM QbR QdV Qj5 Qb9 Qm7 QfT QlD QN Qaq Qas Qad Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QYt QfJ QmQ QQ QbA QcL.

Import QcYw QLx.

Lemma Yibx(s t:S)dir hp top parts records zones index ws item:
YlK s dir ->YaC s ws item ->YaC t ws item ->
YcM s hp dir parts records zones ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
forall a,YB b len a ->memory t a=memory s a) ->
YlK t dir.
Proof.
intros(Layout&Zones)Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(Yibw s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(Yhcc s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Q84.

Module QvL.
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

Local Example Yiby:
forallb(YaG Yibc writer_family)(functions guestAst)=true/\
YjS[]Yca=true/\YhI Yca=true/\
excludes_site YlQ Yl2 Yca=true/\Yibc Yca=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")Yhh)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")Yhh YV=true/\
forallb(entry_ok(Yag false)Yhh)(functions guestAst)=true/\
keeps_key(Yag false)Yhh YV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yibz {F}(s t:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
Yao Yar s=true ->evaluate(YV,dec_clock s)=(None,t) ->
YaJ(w2n hp)(globals t).
Proof.
intros Code H Cap On Run.
destruct Yiby as(Table&Marks&Pure&NoInit&Mark).
assert(NoReset:forall p z a,reached Yca s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YeQ s On)as(w&Guard&NZ&Cl).
refine(Ym9 Yca s(w2n hp)Code NoReset Yibc Table Marks Pure _
Yca t _ Mark).
- exists hp;exact(conj H(conj(N.le_refl _)Cap)).
- eapply reached_child;[apply reached_root|exact(while_next_run _ _ _ w None t Guard NZ Cl Run(or_introl eq_refl))].
Qed.

Lemma YAg {F}(s t:state 64 F)dir ceiling:
Yl t=Yl s ->YyI s dir ceiling ->YyI t dir ceiling.
Proof.
intros E(hp&parts&records&zones&Dir&Reads).
exists hp,parts,records,zones;split.
- exact(Yt1 s t hp dir parts records zones E Dir).
- change(Y4J(Yl t)hp dir parts records zones ceiling);now rewrite E.
Qed.

Import QlD.
Section Prefix.
Context {F:Type}(Live:state 64 F->Prop)(s:state 64 F)(dir:word 64)(ceiling lower lo:N)(owns:word 64->N->Prop).

 
Definition Yic0:Prop:=
forall x y,QbB.driver_prefix s x ->live_history Live s x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->Live x ->Live y ->
Ye3 dir lo ceiling owns x ->
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir ceiling parts records zones index/\
(forall b len,Yeo x hp dir parts records zones b len \/YZ index b len ->
forall a,YB b len a ->memory y a=memory x a).

Theorem YA4:
mapped s ->Ye3 dir lo ceiling owns s ->Yic0 ->
forall x,live_history Live s x ->Yao Yar x=true ->lower<clock x ->
Ye3 dir lo ceiling owns x.
Proof.
intros M Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(Ynv dir lo ceiling owns s(Yc4 s)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
specialize(IH On ltac:(lia)).
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)IH)
as(hp&parts&records&zones&index&H&Cap&Frozen&Keep).
pose proof(path_mapped _ _ _ _ M(Yck s a Prefix))as Ma.
destruct(Yibz a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct directory_checks as(C&K&I&J).
exact(covered_step dir lo ceiling owns a b hp top parts records zones index IH Frozen Ma H Pt Grow D B
(Yap _ _ C(YV,dec_clock a)(proj1 Ma)K _ _ Run)
(Yap _ _ I(YV,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End Prefix.
End QvL.

Module QzO.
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

Import QcM QbR QeG Qkp Qah QdV QaX Qbe QcO Qa4 QQ Qcm Qab Qq8 Q84 QfT QmL QlG QlD Qoi QvL QH7 Qiv Qaq Qas QEv Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yic1(s:S)dir area tx:
YdQ s dir(YcW area tx) ->
YQt s dir tx(dimword 64).
Proof.
intros(h&ps&rs&zs&D&_&_&Lists).
exists h,ps,rs,(YGu zs(fun _ _=>YcW area tx)).
split;[exact(YhdC s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p&len& (Bound&_) &Lo&Hi)].
left;lia.
Qed.

Theorem Yic2(Live:S->Prop)head dir(tx:word 64)high lo owns:
mapped head ->Ye3 dir lo(w2n tx)owns head ->
YQt head dir tx(dimword 64) ->
Yic0 Live head dir(w2n tx)high lo owns ->
forall x,live_history Live head x ->Yao Yar x=true ->high+1<clock x ->
YQt x dir tx(dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h&ps&rs&zs&Dir&Gap).
exists h,ps,rs,zs;split;[exact(Yt1 head(Yc4 head)h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(YA4 Live head dir(w2n tx)high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)
as(hp&parts&records&zones&index&H&Cap& (h&Dir&_) &Keep).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M(Yck head a Prefix))as Ma.
destruct(Yibz a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YhcW a b dir tx(dimword 64)hp top parts records zones(IH On ltac:(lia))
Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
refine(Yap(strlit "bal_accounts")Yhh _(YV,dec_clock a)(proj1 Ma)_ _ _ Run);
vm_compute;reflexivity.
Qed.

Definition Yps(s:S)dir(tx:word 64) :=
YyI s dir(w2n tx) /\YQt s dir tx(dimword 64).

Lemma Yic3(s t:S)dir hp top parts records zones index ws item(tx:word 64):
YQt s dir tx(dimword 64) ->
Yqw s dir(w2n tx)parts records zones index ->
YlK s dir ->YaC s ws item ->YaC t ws item ->
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yeo s hp dir parts records zones b len \/YZ index b len ->
forall a,YB b len a ->memory t a=memory s a) ->
YlK t dir/\Yps t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h&Dir&_&Name&Ready).
pose proof(proj1 Dir)as Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
split;[exact(Yibx s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(YhbK t dir(w2n tx)parts records zones index
(YOo s t dir(w2n tx)parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(YhcW s t dir tx(dimword 64)hp top parts records zones Gap Dir M Dom Byte Pt Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End QzO.

Module QcYx.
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
Import Parameters.
Import QaB Qch QY QT QbZ QU QeZ Qf4 QBo QZ QbF Qap QnO QaF QaN QQ QaL Qbn Qcg Qeh Qac Qag Qb7 QgH QN QzB Qxi Qgy Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma Yic4 {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->
Yj t ev offset=Yj s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[112;168;176] ->Yd0b t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(Yd0d s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Ydn in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma Yic5 {F}(s t:state 64 F)ev:Yy t=Yy s ->Yj t ev offset=Yj s ev offset.
Proof. intro E;unfold Yj;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem Yic6 {F}(s t:state 64 F)ev rec ret:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->YjL s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t ev offset=Yj s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&Cur&Empty&St).
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Yj before ev offset=Yj s ev offset/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdA9 s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(Yic5 s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yy F)Hst)(YdA9 s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(YhZ s st ev rec Same Live)as(V&R&B&P).
pose proof(Yic4 st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YVY st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_&Cu&_).
split;[rewrite(Yic5 u before ev(f_equal(@Yy F)Res)),Height;exact(Yic5 s st ev Same)|change(FLOOKUP(globals(Yl before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H&CurB);rewrite(Yic5 last t ev End),<-H.
destruct(YJD _ _ _ _ CurB Tail)as(_& [Same|(_&Safe)]);unfold Yj;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yic7 {F}(s u:state 64 F)ev rec:
code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ykz "frame_start")Ycg u prepared s ->Yj u ev offset=Yj s ev offset.
Proof.
intros C Fr Gap R Path;destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
assert(Max:offset<=176)by lia.
destruct(YTO s last rec C R Snap)as(_&Keep);rewrite(Yic5 last u ev(eq_sym Same));unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End QcYx.

Module QcYy.
Import Qsl Qkj Qas QcTf Qdr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQD Qb5 QbV Qar QT QU Qcc Qev Qai Qav3 Qaf QbnM QJ QqU Qcf Qfc Qaa QN QG QTl QcYg Qad QVA Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
End QcYy.

Module QcYz.
Import QcTy QcTp QcTv Qdr QcTw.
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
Import QaA Qgd Qb2 QbV QBA Qar QY QT Qah Qks QU QSJ Qnk QAN Qce Q5X Qan QZ Qap QlI Qaj QaH QQ QacS Qa8 QcB Quw Qab Qai Qbn Qjs Qf8 QJ QaV Qac QcTv QcU1 QcW Qaa QN Qaq QiW QG Qaz QavE QavD Qbt Qbi Qct Qtc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfV s msg bs ->Ydc s child msg ->Ygb s(child+n2w 168)%w ->
Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Ydt false rv,t) ->lower<=clock t ->
(forall ptr,Yj s msg 24=Word ptr ->aligned 3 ptr/\w2n YG<=w2n ptr/\
forall nib,FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
Yaw s ->Yaw t/\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycf s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YD7 false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEu s msg bs Inputs)Run)
as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
Ywi,call)=(Ydt false rv,end_))in R.
destruct(YEw false YaI s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (YhN(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaU ent bs tx msg fence first owns).
{ change(YaU(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Before:Yf7 ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yz5 s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al&Sp&Low).
destruct(YEf input ctxt s0 k out YaI s D Out Site)as(owner&nib&B&Nib&Above).
assert(NibE:FLOOKUP(globals ent)YaH=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yl ent))YaH=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(YiQK input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yce s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(YiQM input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yce s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,Ycy ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxr bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeGa input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaU post bs tx msg fence first owns).
{ change(YaU(Yl post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yaw t/\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Yci s ent ef bs tx
(YdZ s s ent bs tx(eq_trans En Same)(Yjj s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_&_&_&_&_&_&_&_&_&_&_&_&BsE&TsE&_).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YiQI ent bs pl rows n bo arr tx log buf ptr
(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi)
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front
(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear
(YdZ sys s ent bs tx(eq_trans En Same)Seed)
(proj1(Yce s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yl ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit)Cover Message _
(Yn8 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)
(Yz5 ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)
_ FinalTables(Yce ef post Frame Held)Tail).
all:assert(Observed:forall a,Ykt s msg a ->memory post a=memory s a)
by(intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbD _ _ _ _ Next).
- unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yak _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Ytu child Fr)as(High&FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcYz.

Module QcZ0.
Import QcTy QcTp QcTv Qdr QcTw.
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
Import QaA Qgd Qb2 QbV QBA Qar QY QT Qah Qks QU QSJ Qnk QAN Qce Q5X Qan QZ Qap QlI Qaj QaH QQ QacS Qa8 QcB Quw Qab Qai Qbn Qjs Qf8 QJ QaV Qac QcTv QcU1 QcW Qaa QN Qaq QiW QG Qaz QavE QavD Qbt Qbi Qct Qtc QcYz QcU2 QcU4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
 
Theorem Yic8 input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI s ->
lower<=clock(snd(evaluate(YaI,s))) ->
YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfV s msg bs ->Ydc s child msg ->Ygb s(child+n2w 168)%w ->
Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Ydt false rv,t) ->lower<=clock t ->
(forall ptr,Yj s msg 24=Word ptr ->aligned 3 ptr/\w2n YG<=w2n ptr/\
forall nib,FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
Yaw s ->Yaw t/\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycf s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YD7 false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEu s msg bs Inputs)Run)
as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
Ywi,call)=(Ydt false rv,end_))in R.
destruct(YEw false YaI s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (YhN(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaU ent bs tx msg fence first owns).
{ change(YaU(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Before:Yf7 ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yz5 s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al&Sp&Low).
destruct(YEf input ctxt s0 k out YaI s D Out Site)as(owner&nib&B&Nib&Above).
assert(NibE:FLOOKUP(globals ent)YaH=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yl ent))YaH=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(YiQK input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yce s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(YiQM input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yce s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,Ycy ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxr bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YiQS input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaU post bs tx msg fence first owns).
{ change(YaU(Yl post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yaw t/\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Yci s ent ef bs tx
(YdZ s s ent bs tx(eq_trans En Same)(Yjj s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_&_&_&_&_&_&_&_&_&_&_&_&BsE&TsE&_).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YiQI ent bs pl rows n bo arr tx log buf ptr
(Yn8 ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi)
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front
(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear
(YdZ sys s ent bs tx(eq_trans En Same)Seed)
(proj1(Yce s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yl ent)x=memory s x);now rewrite En,Same. }
refine(YiQU input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit)Cover Message _
(Yn8 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)
(Yz5 ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)
_ FinalTables(Yce ef post Frame Held)Tail).
all:assert(Observed:forall a,Ykt s msg a ->memory post a=memory s a)
by(intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbD _ _ _ _ Next).
- unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yak _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Ytu child Fr)as(High&FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcZ0.

Module QcZ1.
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
Import QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import words.
Import Q7i QcSq Qjg Qch QjP Qks Qbh QwM QSH Qe3 Qcd Qae QaG Qak QaK QaE Qat Qg7 QZT Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz.

Import QYo QAn QbnK QcSj Qbn8 Ql7 QhF QpV Q8T QbY QaC Qcm Qfy Qia QcT3 Qcy Qb4y QcL Qbo QgN Qfd QcT0 QcT4 QwD QcTG QmL QJH Qbpe Qb4Y Qb4u Qb4a QcT6 QcTL QbR QbZ Qb0N QbF Qiy Qbn Qb5L Qbp QTN QmF Q5S Qaq QaR QQ2 Qb1 QBA Qacd Qan QaF QaH Qa8 Qmb Qbv Qavw QcW QrN QbO Qtc QcYi QcYl QeW Qaz QcGy QcYn Qaw1 Qaw0 QaB QjH Qcf Qd7 QaN QaD0 QcYr QcTV QcTT QzO QcJ Qc5F Qgy QcQD QacS Qb8 Qbz QcYx Qavs Q5q Qavt Qc5B Qayk QbWL QbI Q0f Qba QcTy Qsl Qkj Qdr QDA QBg QlS Qas Qad QaA Qgd QcQF Qb5 QbV Qar QY QT QU Qcc Qau QbG QZ QlI Qaj Qev QcTY QQb QDQ QQ QaL Qyh Qab Qai Qf8 Qav4 Qaf QbnM QJ QaV Qavy Qac Qag QqU QcYy Qfc Qaa QN QiW QG QTl Qavb Qav5 QcYg Qbi QVA Qct Qap Qcg QbWH Qeh Qcu Qam Qay Qb7 QcB QcYz QcZ0 QcYd QcTM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yic9 input ctxt s0 k out sys s post lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->Yan s msg 152 first ->
Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnX s bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) ->
(forall ptr,Yj s msg 24=panSem.Word ptr ->aligned 3 ptr/\w2n YG<=w2n ptr/\
forall nib,FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
Yaw s ->Yaw post.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan Geometry Live.
pose proof(Yn _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached Yax s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YD QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yy post=Yy finish ->
Yaw finish ->Yaw post).
{ intros finish Domain Byte Eq L;destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
exact(YG3 finish post Eq ltac:(now rewrite Dp,Domain)ltac:(now rewrite Bp,Byte)L). }
destruct(YaN YI preparation s)as(work&W).
destruct(YBd s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- exact(Step s eq_refl eq_refl Data Live).
- pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:YgX depth msg te)by(unfold YgX,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Ycf depth child 112 Md Record);[lia|reflexivity]).
destruct(YPf false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)
as(dispatch&ended&val&Here&Frame&Eval&End).
pose proof(Yn _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(Yn _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(Yn _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(YiNm s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcW area tx)owns Cover Ms Group Scan Fr ltac:(now rewrite G)ltac:(now rewrite G))as(Own&Bound).
assert(Slot1:Yan dispatch msg 152 first)
by(destruct Slot0 as(Dm&Cm);split;[now rewrite D1|unfold Yj in*;now rewrite Dt]).
assert(Args:YfV dispatch msg bs)by(unfold YfV,Yj in*;now rewrite Dt).
assert(Handle:Ydc dispatch child msg)by(unfold Ydc,Yj in*;now rewrite G,Dt).
assert(Slot:Yan dispatch child 112 msg)
by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Mc);apply(Ycf dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:Ygb dispatch(child+n2w 168)%w).
{ apply(Yt4 start s depth dispatch lower child _ M
(Yae _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaI,dispatch)))).
{ pose proof(YaO _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:Yj dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
assert(Before:Yf7 dispatch bs pl rows n bo arr tx log buf cell dir floor(w2n fence)).
{ destruct(Yhd6 dispatch bs pl rows n bo arr tx log buf cell dir floor _ Bound)
as(h1&p1&r1&z1&X1&A1&A2&A3&A4&A5&Rd&Ix).
exists h1,p1,r1,z1;do 6(split;[assumption|]);split.
- intros b k0 Q;pose proof(Rd b k0 Q);lia.
- intros it N1 R1 b k0 Q;pose proof(Ix it N1 R1 b k0 Q);lia. }
assert(DataD:Yy dispatch=Yy s)by(unfold Yy;now rewrite Dt,G).
destruct(Yic8 input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out(Yn _ _ _ _ _ _ Sub Site)Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Before Slot1 Prior Saved Eval EndCut
ltac:(intros ptr Rd;unfold Yj in Rd;rewrite Dt in Rd;rewrite G;exact(Geometry ptr Rd))
(YG3 s dispatch DataD D1 Byte Live))as(Le&_).
destruct(evaluate_invariants _ _ _ _ Eval)as(De&_&Be&_).
refine(Step ended _ _ _ Le).
+now rewrite De,D1.
+now rewrite Be,Byte.
+rewrite Data;exact(f_equal Yy End:Yy(Yl finish)=Yy(Yl ended)).
Qed.

 
Theorem YicA(x y head:state 64 HostMemory.HostMemory)child rec:
mapped x ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya3 x child rec ->YjL x child ->
evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->
Ycj head/\YF head child/\
(forall i,i=16 \/i=112 \/i=168 \/i=176 ->Yj head child i=Yj x child i).
Proof.
intros Mx Fr Bottom Gap St Quiet Call Head.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Me:mapped en)by exact Mx.
pose proof(YdCG en z child rec ret Me Fr Gap St Quiet Body)as Sz.
assert(Eq:Yy head=Yy z).
{ change(Yy(Yl head)=Yy z);rewrite Head,Ey;reflexivity. }
pose proof(YhZ z head child rec Eq Sz)as Sh.
split;[exists child,rec;exact(conj Fr(conj Bottom(conj Gap Sh)))|split;[exact(proj1 Sh)|]].
intros i Slot;transitivity(Yj z child i);[unfold Yj;now rewrite(f_equal fst Eq:memory head=memory z)|].
change(Yj x child i)with(Yj en child i).
destruct Slot as[->|Slot];[exact(YgO7 en z child rec ret Me Fr Gap St Quiet Body)|].
exact(Yic6 i Slot en z child rec ret Me Fr Gap St Quiet Body).
Qed.
End QcZ1.

Module QcZ2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ QaRJ QdR QQ7 QaBO QaRI QcD.
Import option.
Import Qa0K Qa0M Qa0c Qa28 Qdl Qmk Qa22 Qhm Qig Qag QcD QaRH Qa2f Qa2e Qa0d QaJ Qxi QeZ QaRJ Qjq.

Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU Qb7 QaZ QdG QzB QkG Q8d QaRI Qeh.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YicB(x:panSem.v 64):Some(panSem.Return x)<>Some(TimeOut:panSem.result 64).
Proof. discriminate. Qed.

 
Lemma YicC {F}(p:prog 64)(a b u v:state 64 F)x y:
b=set_clock(clock b)a ->
evaluate(p,a)=(Some(panSem.Return x),u) ->evaluate(p,b)=(Some(panSem.Return y),v) ->
x=y/\Yl u=Yl v/\locals u=locals v.
Proof.
intros Eq A B.
pose proof(evaluate_add_clock_eq p a(Some(panSem.Return x))u(clock b) (conj A(YicB x)))as A1.
pose proof(evaluate_add_clock_eq p b(Some(panSem.Return y))v(clock a) (conj B(YicB y)))as B1.
assert(Same:set_clock(clock b+clock a)b=set_clock(clock a+clock b)a)
by(rewrite Eq at 2;rewrite N.add_comm;destruct a;reflexivity).
rewrite Same,A1 in B1.
pose proof(f_equal fst B1)as Ex;pose proof(f_equal snd B1)as Est;cbn[fst snd]in Ex,Est;clear B1.
split;[injection Ex as Ex;exact Ex|].
split;[exact(f_equal Yl Est)|exact(f_equal(@locals _ _)Est)].
Qed.

Lemma YicD {F}(s t:state 64 F)ls:
Yl t=Yl s ->
set_locals ls(dec_clock t)=set_clock(clock(set_locals ls(dec_clock t)))(set_locals ls(dec_clock s)).
Proof. intro E;destruct s,t;cbn in E|- *;injection E;intros;subst;reflexivity. Qed.

Definition index_tail:prog 64:=match Yh guestFn_precompile_index with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Definition YicE:prog 64:=match index_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition YicF:prog 64:=match YicE with Dec _ _ _(Dec _ _ _ p)=>p|_=>panLang.Skip end.

Lemma YicG {F}(s u:state 64 F)x:
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->
(FLOOKUP(locals s)(strlit "z")=Some(ValWord(n2w 0)) /\x=ValWord(n2w 0)) \/
(FLOOKUP(locals s)(strlit "z")<>Some(ValWord(n2w 0)) /\evaluate(YicE,s)=(Some(panSem.Return x),u)).
Proof.
intro E;change index_tail with(Seq(If(Cmp Equal(Var Local(strlit "z"))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)YicE)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "z"))as[[[w]| | ]|]eqn:Z;try discriminate E.
cbn[word_cmp ValWord]in E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- left;split;[reflexivity|].
assert(T:bool_decide(n2w 0=n2w 0:>word 64)=true)by(apply bool_decide_spec;reflexivity).
rewrite T in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[|discriminate E].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;injection Q as<-;reflexivity.
- right;split;[intro Q;injection Q as Q;exact(Nz Q)|].
assert(T:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;exact E.
Qed.

Ltac index_step Hi Lo A:=
match type of A with
|context[evaluate(_,_)]=>first[rewrite fix_clock_evaluate in A|rewrite evaluate_eqn in A];cbn[evaluate_body eval extra.OPT_MMAP fst]in A
|context[FLOOKUP(locals _)(strlit "hi")]=>rewrite Hi in A;cbn[ValWord word_cmp negb fst]in A
|context[FLOOKUP(locals _)(strlit "lo")]=>rewrite Lo in A;cbn[ValWord word_cmp negb fst]in A
|context[bool_decide ?P]=>first
[match goal with Q:bool_decide P=_|-_=>rewrite Q in A end
|let Q:=fresh "Q" in destruct(bool_decide P)eqn:Q in A];cbn[negb fst]in A
|context[N.leb ?m ?n]=>let Q:=fresh "Q" in destruct(N.leb m n)eqn:Q in A;cbn[fst]in A
|context[option.OPTION_BIND]=>cbn[option.OPTION_BIND option.OPTION_MAP list.EVERY List.map List.fold_right wordLang.word_op Basics.compose ValWord andb]in A
end.
 
Lemma YicH {F}(s t u v:state 64 F)hi lo x y:
FLOOKUP(locals s)(strlit "hi")=Some hi ->FLOOKUP(locals s)(strlit "lo")=Some lo ->
FLOOKUP(locals t)(strlit "hi")=Some hi ->FLOOKUP(locals t)(strlit "lo")=Some lo ->
evaluate(YicF,s)=(Some(panSem.Return x),u) ->evaluate(YicF,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Hs Ls Ht Lt Rs Rt.
cbv[YicF YicE index_tail Yh guestFn_precompile_index body]in Rs,Rt.
pose proof(f_equal fst Rs)as A;pose proof(f_equal fst Rt)as B;clear Rs Rt.
destruct hi as[[hi]| | ];[|repeat index_step Hs Ls A;discriminate A ..].
destruct lo as[[lo]| | ].
all:repeat index_step Hs Ls A;try discriminate A.
all:repeat index_step Ht Lt B;try discriminate B.
all:cbv[ValWord]in A,B;try congruence.
Qed.

Lemma YicI {F}(s t u v:state 64 F)addr z x y:
Yl t=Yl s ->
Ya s(strlit "addr")addr ->Ya t(strlit "addr")addr ->
FLOOKUP(locals s)(strlit "z")=Some z ->FLOOKUP(locals t)(strlit "z")=Some z ->
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->evaluate(index_tail,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Eq As At Zs Zt Rs Rt.
assert(Me:memory t=memory s)by exact(f_equal(@memory _ _)Eq).
assert(Md:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs _ _)Eq).
assert(Mb:be t=be s)by exact(f_equal(@be _ _)Eq).
unfold Ya in As,At.
cbv[index_tail Yh guestFn_precompile_index body]in Rs,Rt.
 
assert(ByteSame:forall c(s1 t1:state 64 F),Yl s1=Yl s ->Yl t1=Yl s ->
FLOOKUP(locals s1)(strlit "addr")=Some(ValWord addr) ->FLOOKUP(locals t1)(strlit "addr")=Some(ValWord addr) ->
eval t1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))=eval s1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))).
{ intros c s1 t1 E1 E2 L1 L2;cbn[eval extra.OPT_MMAP];rewrite L1,L2.
rewrite(eq_trans(f_equal(@memory _ _)E2)(eq_sym(f_equal(@memory _ _)E1)):memory t1=memory s1),
(eq_trans(f_equal(@memaddrs _ _)E2)(eq_sym(f_equal(@memaddrs _ _)E1)):memaddrs t1=memaddrs s1),
(eq_trans(f_equal(@be _ _)E2)(eq_sym(f_equal(@be _ _)E1)):be t1=be s1);reflexivity. }
destruct(YicG s u x Rs)as[(Z0& ->)|(Nz&Rs1)].
{ destruct(YicG t v y Rt)as[(_& ->)|(Nz&_)];[reflexivity|].
exfalso;apply Nz;rewrite Zt,<-Zs;exact Z0. }
destruct(YicG t v y Rt)as[(Z0&_)|(_&Rt1)].
{ exfalso;apply Nz;rewrite Zs,<-Zt;exact Z0. }
destruct(returned_decl _ _ _ _ _ _ _ Rs1)as(hi&us&Hs&Rs2&_).
destruct(returned_decl _ _ _ _ _ _ _ Rt1)as(hi' &ut&Ht&Rt2&_).
rewrite(ByteSame _ s t eq_refl Eq As At),Hs in Ht;injection Ht as<-.
destruct(returned_decl _ _ _ _ _ _ _ Rs2)as(lo&ws&Ls&Rs3&_).
destruct(returned_decl _ _ _ _ _ _ _ Rt2)as(lo' &wt&Lt&Rt3&_).
rewrite(ByteSame _(set_var(strlit "hi")hi s)(set_var(strlit "hi")hi t)eq_refl Eq
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact As)
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact At)),Ls in Lt;injection Lt as<-.
refine(YicH _ _ _ _ hi lo x y _ _ _ _ Rs3 Rt3);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

 
Theorem YicJ {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yi/\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yy before=Yy z/\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yi/\evaluate(Y0d,handler)=(None,before))) /\
evaluate(Y39,before)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[assumption|split;[reflexivity|cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y0d in B2 end.
destruct(evaluate(Y0d,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(Yio Y0d eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.

 
Lemma YicK {F}(s en u:state 64 F)addr:
Yl en=Yl s ->Ya en(strlit "addr")addr ->
evaluate(Yh guestFn_precompile_index,en)=(Some(panSem.Return(ValWord(n2w 0))),u) ->YQw s addr.
Proof.
intros Eq A Run entry last rv Eq1 A1 Run1.
pose proof(eq_trans Eq1(eq_sym Eq):Yl entry=Yl en)as Same.
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ _ eq_refl))Run)
as(args&pc&ls&sh&ret&w&fin&Args&Look&Call&Tail&_).
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ _ eq_refl))Run1)
as(args1&pc1&ls1&sh1&ret1&w1&fin1&Args1&Look1&Call1&Tail1&_).
unfold Ya in A,A1.
cbn[extra.OPT_MMAP eval]in Args,Args1;rewrite A in Args;rewrite A1 in Args1.
cbn in Args,Args1;injection Args as<-;injection Args1 as<-.
assert(Ce:code entry=code en)by exact(f_equal(@code _ _)Same).
rewrite Ce,Look in Look1;injection Look1 as<- <- <-.
destruct(YicC pc _ _ _ _ _ _(YicD en entry ls Same)Call Call1)as(<- &Post&_).
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals en)w))=(Some(panSem.Return(ValWord(n2w 0))),fin))in Tail.
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals entry)w1))=(Some(panSem.Return rv),fin1))in Tail1.
symmetry;refine(YicI _ _ _ _ addr ret _ _ _ _ _ _ _ Tail Tail1).
- exact(eq_sym Post).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A1.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

 
Lemma YicL {F}(s t:state 64 F)addr r:
mapped s ->Ya s(strlit "ca")addr ->evaluate(Ycac,s)=(r,t) ->
r=None \/r=Some(panSem.Return(ValWord(n2w 0))) ->YQw s addr.
Proof.
intros M Ca E Ok;unfold Ya in Ca.
destruct(YPJ _ _ _ _ _ _ _ _(match Ok with or_introl A=>or_introl A|or_intror B=>or_intror(ex_intro _ _ B)end)E)
as(args&pc&ls&sh&ret&w&fin&Args&Look&Call&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ca in Args;cbn in Args;injection Args as<-.
pose proof Look as Body;unfold lookup_code in Look;rewrite(proj1 M),YbSZ in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Ycal,set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(panLang.Const(n2w 0)))(Seq Ycaj(panLang.Return(panLang.Const(n2w 1))))panLang.Skip,
set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
assert(Pi:FLOOKUP(locals(set_var(strlit "pi")ret(set_locals(locals s)w)))(strlit "pi")=Some ret)
by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=set_var(strlit "pi")ret(set_locals(locals s)w))in*.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Pi in Tail.
destruct ret as[[pi]| | ];try solve[injection Tail as<- _;destruct Ok as[Bad|Bad];discriminate Bad].
cbn[word_cmp ValWord]in Tail.
destruct(classical_dec(pi=n2w 0))as[->|Nz].
- refine(YicK s _ w addr _ _ Call);[reflexivity|].
exact eq_refl.
- exfalso.
assert(T:bool_decide(pi=n2w 0)=false)by(destruct(bool_decide(pi=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in Tail;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in Tail;cbn iota in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Ycaj,next))as[[o|]q]eqn:Arm in Tail.
+injection Tail as<- _;destruct Ok as[Bad|Bad];[discriminate Bad|injection Bad as ->].
exact(Yio Ycaj eq_refl _ _ _ Arm).
+rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;injection Tail as<- _;destruct Ok as[Bad|Bad];discriminate Bad.
Qed.

Lemma YicM {F}(s t:state 64 F)msg addr:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
evaluate(Ykh,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->addr=n2w 0 \/YQw s addr.
Proof.
intros M Msg Ca E;destruct(classical_dec(addr=n2w 0))as[->|Nz];[now left|right].
pose proof(Ybd s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;discriminate E. }
pose proof(YKW s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycaf in E;rewrite(evaluate_eqn(Seq a Ycaf))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycac in E end.
destruct(evaluate(Ycac,entry))as[o u]eqn:P in E.
change(YQw entry addr).
refine(YicL entry u addr o M eq_refl P _).
destruct o as[o|];[right|now left].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;exact Q.
Qed.

 
Theorem YicN {F}(x y:state 64 F)child msg:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->
Yj x child 112=panSem.Word msg ->Yj x msg 136=panSem.Word(n2w 0) ->
evaluate(start_call,x)=(None,y) ->~YnR y ->YjL x child.
Proof.
intros Mx Ev Link Zero Call Open.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
assert(OpenZ:~YnR z)by(intro Dz;apply Open;exact(YdFK z y(f_equal(@Yy _)(f_equal Yl Ey))Dz)).
destruct(YicJ _ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yi)Body)
as(en&w&before&last&Same&Ce&Path&Tail&End).
destruct(YdFM _ _ _ Tail)as[Dl|(Done0&Ml)].
{ exfalso;apply OpenZ;exact(YdFK last z End Dl). }
assert(OpenB:~YnR before)by(intro Db;apply OpenZ;exact(YdFK before z(eq_trans End Ml)Db)).
destruct Path as[(v&Pro&Mb&Dv)|(exn&handler&_&Err&_&Ch&Catch)].
2:{ exfalso;apply OpenB.
destruct(Yhs handler before exn Ch Err Catch)as(err&l&u&rv&_&_&Hand&Res).
exact(YdFK u before(f_equal(@Yy F)Res)(YdFL u(YahF _ _ _ Hand))). }
unfold Ya in Done0;rewrite Dv in Done0;injection Done0 as ->.
assert(Se:Yl en=Yl x)by exact Same.
assert(Me:memory en=memory x)by exact(f_equal(@memory _ _)Se).
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Se).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(rewrite Ge;exact Ev).
assert(P:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite Me;exact Link).
destruct(Yays en w child msg _ V P Pro ltac:(discriminate))as(D&A).
assert(T:Yj en msg 136=panSem.Word(n2w 0))by(unfold Yj;rewrite Me;exact Zero).
destruct(Yayq en w child msg _ V D P A T Pro)as(q&Dispatch&_).
destruct(Yj x msg 104)as[addr]eqn:Ca.
exists msg,addr;split;[exact Link|split;[exact Zero|split;[exact Ca|]]].
assert(Map:mapped(YCK en msg))by(change(mapped(Yl en));rewrite Se;exact Mx).
assert(Z:Yj(YCK en msg)msg 104=panSem.Word addr)by(change(memory en(msg+n2w 104)%w=panSem.Word addr);rewrite Me;exact Ca).
destruct(YicM _ _ msg addr Map eq_refl Z Dispatch)as[->|Miss];[now left|right;left].
intros e l rv Fe Ae Re;exact(Miss e l rv(eq_trans Fe(eq_sym Se))Ae Re).
Qed.
End QcZ2.

Module QT9.
Import Qdf QeE Qah QbZ QbF Qa9 Qiy QbI QacS Qbn Qb5L Qb4y QcTC QwD QlG QmL Qb4Y Qb4u Qb4a QmF Q8E QcC6 QcW QcTF QcTM QcTW QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE Q9g Q8d QZ QaK QaG Qak QcC6 QcTA Qg7 QVa QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV Q8T Qar QY QbY QaF QaC Qa8 Qcm Qai Qeh Qfy Qia QcT3 QcW Qcy Qb4y Qaq Qas QcL Qbo QQ QgN Qfd QcT0 QcT4 Qac QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag QYW QcT9 QTN Q9g Q8d QZ QaK QaG Qak QcTA Qg7 QVa QZn QNF Qb5 Qb8 Qb0T Qap QcC6 Qcu Qcg Qct QcQF QcQD Qb0N Qg6 QL9 QcTY QcC3 Qavb QacS QcU4 QcYX QcYd QcZ1 QkG QcZ2.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=
exists bo arr pl rows n bs cell,YbP sys bo arr pl rows n bs cell/\YdV start sys bs arr/\
w2n bs+80<=w2n(YE bs) /\w2n cell+8<=w2n bs/\
(forall b pl0,reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl0 ->pl0=pl).

 
Theorem YicO {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start Yb5u en ->
exists x y,reached QG.entry_call start Ycg x/\evaluate(start_call,x)=(None,y) /\
Yl en=Yl y/\clock en<=clock x/\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf8 _ _ _ D P QG.entry_call start en Yb5u Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
unfold Yb5w in N;apply bool_decide_spec in N;subst f.
assert(I:Yb5x p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Yf8 _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb64 in T;subst q.
assert(S:u=v).
{ unfold Yu8 in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Yf8 _ _ _ D2 P2 QG.entry_call start v Yu8 Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb65 in T;subst q;unfold Ycg in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E)end.
change(clock v-1<=clock x/\clock v-1<=clock v);lia.
Qed.

Theorem YicP {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start Yb5u en ->
exists x y,reached QG.entry_call start Ycg x/\evaluate(start_call,x)=(None,y) /\
Yl en=Yl y/\clock en<=clock x.
Proof.
intros Code R;destruct(YicO start en Code R)as(x&y&A&B&E&T&_).
exists x,y;exact(conj A(conj B(conj E T))).
Qed.

 
Definition YicQ(p head:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell msg fence first area:=
exists dir floor packet stop,
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n(YE bs)+64<=w2n arr+128/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaU head bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
YnX head bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) /\YJI p head tx.

Lemma YicR(s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
YbP s bo arr pl rows n bs cell ->Yh8 s(YcW(fun _ _=>True)).
Proof.
intros Cat hp dir Ptr Name;destruct(YhbL s bo arr pl rows n bs cell Cat hp dir Ptr Name)as(h&ps&rs&zs&D&Read&Idx&Lists).
assert(Ext:forall p k,YPm hp p k ->YcW(fun _ _=>True)hp p k)by(intros b k H;split;[exact H|exact Logic.I]).
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros b k J;exact(Ext b k(Read b k J)).
- intros ix N R b k J;exact(Ext b k(Idx ix N R b k J)).
- intros ad J k;exact(YDM s _ _ ad _ _ Ext(Lists ad J k)).
Qed.

 
 
Definition YicS(start sys head:state 64 HostMemory.HostMemory)child msg bs:=
Ycj head/\YF head child/\Yj head child 112=Word msg/\Yj head child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj head msg 32=Word ptr) /\Ybg head child msg/\
(YcG sys bs ->
(exists b pl0,reached QG.entry_call start YaV b/\Ya b(strlit "pl")pl0) ->Yaw head).
Definition YicT(start sys p head:state 64 HostMemory.HostMemory)child msg:=
exists bo arr pl rows n bs cell tx log buf fence first world item te tab ak,
let owns:=Ymo world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
YbP sys bo arr pl rows n bs cell/\
(forall b pl0,reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl0 ->pl0=pl) /\
Yaj bs tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
Yeer p msg bs te tab ak/\opened_child_layout p child/\Yj p child 112=Word msg/\
Ybg p child msg/\
Ya9 start world/\YaC sys world item/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\Ytb bs tx msg item/\
YaU head bs tx msg fence first owns/\YbU head tx world item/\Ycd head world bs/\
Ybz head msg/\
(forall area,Yh8 sys(YcW area) ->YicQ p head bs pl rows n bo arr tx log buf cell msg fence first area) /\
YicS start sys head child msg bs/\
exists address,YF4 head tx log address/\
(Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head)((ev,rec)::tail)).

 
Theorem YicU input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->
exists x y p child msg,reached QG.entry_call start Ycg x/\evaluate(start_call,x)=(None,y) /\
Yl head=Yl y/\reached QG.entry_call start Yax p/\lower<=clock x/\lower<=clock y/\
(YiNx start x p msg \/
Yaov start x p msg \/
(exists sys sc,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe sc/\Ya sc(strlit "m")msg/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax p/\lower<=clock sys/\
(system_entry_ready start sys ->~YnR head ->YF x child/\YjL x child/\
YicT start sys p head child msg))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YicO start head(proj1 M)At)as(x&y&Rx&Run&Eq&Tx&Ty).
destruct(YiO0 input ctxt s0 k x lower D U P Rx)
as(p&s&o&child&t&msg&Rp&Prep&Txs& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]];[now left|now(right;left)|right;right].
destruct(Yeeq input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(Yn _ _ _ _ _ _ Rr(YdO _ _ _ _ _ Fr))as Rsc.
pose proof(Yn _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(YaE _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid)Open.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&
world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yj in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
destruct(YiO2 input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)
D Rs Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts)))))Handle Group(conj Lo EndTx)ltac:(lia)Bs Work Cached Pl
(fun b len Seg=>proj1(Gap b len Seg))
(Prefix(n2w 0)ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as(Own&Cx&Px).
assert(U1:YD QG.entry_call start(lower+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(ActiveQuiet:YF x child/\YjL x child).
{ destruct(Y6i start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(YiO8 input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&TLow&THigh&Field&Word).
destruct(YhiZ input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first
D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)
as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd9o input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMw p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMw p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfn(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydx;rewrite Gz;exact Key).
destruct(YbH _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybj _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
split;[unfold YF;rewrite Gs,Gz;exact KeyEv|].
apply(YicN x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(Yj s child 112);[|exact Ks].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yj s msg 136);[|exact Flag].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(YdFK y head _ Dy);change(Yy(Yl head)=Yy y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active&Quiet);split;[exact Active|split;[exact Quiet|]].
destruct(YiO5 input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf msg fence first world item
D U1 P1 Rx ltac:(lia)Active Own Quiet Px Cx Run Eq Base(conj Lo EndTx)Gaps
(fun b len Seg=>proj1(proj2(Gap b len Seg))))as(Gh&Ch&Ph&Storage).
pose proof Group as(hpG& ? & ? & ? &HpG&_&MaxG&BTG&TFG&FMG&MFG&FHG&_).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(YiOx input ctxt s0 k lower x y head child D U1 P1 Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
assert(StoreLow:forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
{ assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd9o input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec&Cur&Bottom&Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(YMw p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfn(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydx;rewrite Gz;exact Key).
destruct(YbH _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
intros a L;rewrite Keep,Mz;[reflexivity|intro Bad;subst a;rewrite Yq in L by lia;lia]. }
assert(WarmHead:Ybz head msg).
{ pose proof Facts as(Env& (_&S152) & (_&S160) &E1&E2&Inputs).
destruct(Yeec p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab Group S152 E1)as(h1&a1&H1&Ta&A1&Small).
destruct(Yeed p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ak Group S160 E2)as(h2&a2&H2&Tz&A2).
destruct(YhiX 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h1 a1
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Ta ltac:(rewrite A1;exact S152)H1(fun _=>Small)Prep)
as(_&_&_&_&_&_&_&Keep1&_).
destruct(YhiX 160(or_intror eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h2 a2
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Tz ltac:(rewrite A2;exact S160)H2 ltac:(intros F;discriminate F)Prep)
as(_&_&_&_&_&_&_&Keep2&_).
rewrite A1 in Keep1;rewrite A2 in Keep2.
assert(Cell:forall i,i<=168 ->memory head(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=scratchStart)
by(rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MaxG;lia);lia).
rewrite HeadLow,StoreLow by exact B;reflexivity. }
unfold Ybz,Yaa;rewrite !Cell by lia;unfold Yj in Keep1,Keep2;rewrite Keep1,Keep2.
exact(conj TabLow TabGap). }
assert(ScanHead:forall area,Yh8 sys(YcW area) ->YicQ p head bs pl rows n bo arr tx log buf cell msg fence first area).
{ intros area Seed;subst first.
destruct(Y6i start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(YiOL input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(YcW area)Seed
D Out To U P Rsc ltac:(lia)Cat CellFit)
as(tx1&log1&buf1&dir&floor&J1&KB1&Front&_&ArrFloor&ArrBuf&_&BufFit&KeyEarly& (? & ? & ? &_&_&_&_&_&_&Ts1&_) &Scan).
rewrite J in J1;injection J1 as<-;rewrite KB in KB1;injection KB1 as<-;rewrite TsSc in Ts1;injection Ts1 as<-.
destruct(Packet dir floor(YcW area tx)Scan)as(packet&stop&PLow&PSpan&Gp&Sp).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab b len ->owns b len)by(intros b len O;now left).
destruct(YiOj input ctxt s0 k out sys p s z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab area owns
D Out To Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts)))))Handle(proj1(proj2 Facts)) (conj Lo EndTx)ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gp Sp)as(Gx&Sx&Tx0).
destruct(YiOy input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf cell dir floor msg fence tab(YcW area tx)owns
D U1 P1 Rx ltac:(lia)Active Quiet Run Eq Cover Gx Sx)as(Gy&Sy&_).
exists dir,floor,packet,stop;split;[exact ArrFloor|split;[exact ArrBuf|split;[exact BufFit|split;[exact KeyEarly|split;[exact PLow|split;[exact PSpan|]]]]]].
split;[exact Gy|split;[exact Sy|]].
intros a Ha;rewrite<-(Tx0 a Ha);apply HeadLow.
destruct Ha as[In|Hd].
- destruct In as(_&In);lia.
- exact(proj1(YeuN p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab owns a Cover Gp Hd)). }
assert(SeedHead:exists address,YF4 head tx log address).
{ destruct(Y6i start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(YiOB input ctxt s0 k out sys sc lower bs pl rows n bo arr cell D Out To U P Rsc ltac:(lia)Cat CellFit)
as(tx1&log1&address&J1&Ts1&Old).
rewrite J in J1;injection J1 as<-;rewrite TsSc in Ts1;injection Ts1 as<-.
pose proof(Rollback address Old)as Fields0;pose proof Fields0 as(_&_&Z0&J0&C0&_).
destruct(ScanHead _(YicR sys bo arr pl rows n bs cell Cat))as(_&_&_&_&_&_&_&_&_&_&_&_&TxKeep).
exists address.
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
refine(Yev0 p p head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ address(fun _ _ O=>O)Group
(Yn8 p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _(fun _ _ O=>O)Group)
Fields0(fun _ _=>eq_refl)TxKeep _ _).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 Mp);reflexivity.
- pose proof(path_mapped _ _ _ _ M Rx)as Mx.
destruct(YV6 input ctxt s0 k lower x child D U1 P1 Rx ltac:(lia)Active)as(rec&Fr1&Cur&Floor&Bound).
assert(Empty:Ybh x)by exact(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Mx);apply(Ycf x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
assert(GlX:globals x=globals s)by(destruct(Ybj _ _ _ _ Store)as(_&Gs);rewrite Gs;exact(f_equal snd Same)).
assert(Key:forall key,Yevt key=true ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key Ok;change(FLOOKUP(globals(Yl head))key=FLOOKUP(globals s)key);rewrite Eq,<-GlX.
exact(Yevv x y child rec key Mx Active Cur Floor Bound Cells Empty Quiet Ok Run). }
destruct journal_globals_fixed as((_&Fj) & (_&Fc)).
split;[|split].
+rewrite Key by(vm_compute;reflexivity);rewrite(YiOA p s child msg te Mp Layout Link(proj1 Facts)Prep);exact Z0.
+rewrite Key by(vm_compute;reflexivity).
rewrite(Yap _ _ Fj(_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal")Ydj preparation=true)_ _ Prep);exact J0.
+rewrite Key by(vm_compute;reflexivity).
rewrite(Yap _ _ Fc(_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal_cap")Ydj preparation=true)_ _ Prep);exact C0. }
assert(Fields:YicS start sys head child msg bs).
{ pose proof Facts as(Env& (_&S152) & (_&S160) &E1&E2&Inputs).
pose proof Layout as(Fr1&_&rec&Cur&Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Rx)as Mx;pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd9o input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1&Cur1&Bottom&RecFit).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMw p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
assert(GlX:globals x=globals s)by(destruct(Ybj _ _ _ _ Store)as(_&Gs);rewrite Gs;exact(f_equal snd Same)).
assert(KeepX:forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr).
{ pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfn(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydx;rewrite Gz;exact Key).
destruct(YbH _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
intros a L;rewrite Keep,Mz;[reflexivity|exact L]. }
subst first.
destruct(Yhi1 p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab ak child Group Fr1 Links
S152 S160 E1 E2 TabGap)as(hopen&a&storage&RowsP&La&Lb).
destruct(YhiY input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab hopen a storage
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle RowsP Links La Lb Prep)as(PStack&_).
destruct(Ydh7 input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))
as(ev0&rec0&_&_&_&E0p&_&_&PlacedP).
unfold YF in E0p;rewrite(proj1(proj2 Layout))in E0p;injection E0p as<-.
pose proof(Yhi2 s x child rec(PStack PlacedP)Fr1 Top GlX KeepX)as PlacedX.
assert(EmptyX:Ybh x)by exact(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by(rewrite GlX;exact Key).
assert(StackX:Ya3 x child rec)by exact(conj Active(conj CurX(conj EmptyX PlacedX))).
destruct(YicA x y head child rec Mx Fr1 Bottom Top StackX Quiet Run Eq)as(PlacedH&ActiveH&ChildKeep).
destruct(Yib7 input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Prep Links)as(HeightS&To32&LinksS).
destruct(YhiZ input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(MsgS&_).
pose proof(proj1(proj2 Fr1))as RTop;change scratchEnd with 2965299200 in RTop.
change scratchStart with 2952790016 in*.
assert(ChildCell:forall i,i=16 \/i=112 \/i=168 \/i=176 ->Yj head child i=Yj s child i).
{ intros i Slot;rewrite(ChildKeep i Slot);unfold Yj;apply KeepX;intro Bad;apply(f_equal w2n)in Bad.
rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(MsgCell:forall i,i<=168 ->Yj head msg i=Yj s msg i).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=2952790016)
by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj;rewrite HeadLow,StoreLow by exact B;reflexivity. }
split;[exact PlacedH|split;[exact ActiveH|split;[rewrite ChildCell by lia;exact MsgS|split;[rewrite ChildCell by lia;exact HeightS|split]]]].
{ destruct Inputs as(ptr&Low32&High32&_&Field&_);exists ptr;split;[exact Low32|split;[exact High32|]].
rewrite MsgCell,To32 by lia;exact Field. }
split.
{ unfold Yj in ChildCell,MsgCell;unfold Ybg,Yaa in LinksS|-*.
rewrite !ChildCell by lia;rewrite !MsgCell by lia;exact LinksS. }
intros Index(b&pl0&Beacon&Pl0).
destruct(Y6i start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
pose proof(LinksOpen(Yiaz input ctxt s0 k out sys sc lower bs pl rows n bo arr cell
D Out To U P Rsc ltac:(lia)Cat CellFit Index(ex_intro _ b(ex_intro _ pl0(conj Beacon Pl0)))))as LinksP.
destruct(YiO8 input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&_&_&Field&_).
destruct(YiOL input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(YcW(fun _ _=>True))(YicR sys bo arr pl rows n bs cell Cat)
D Out To U P Rsc ltac:(lia)Cat CellFit)
as(tx1&log1&buf1&dir&floor&J1&KB1&Front&_&ArrFloor&ArrBuf&_&BufFit&KeyEarly& (? & ? & ? &_&_&_&_&_&_&Ts1&_) &Scan).
rewrite J in J1;injection J1 as<-;rewrite KB in KB1;injection KB1 as<-;rewrite TsSc in Ts1;injection Ts1 as<-.
destruct(Packet dir floor _ Scan)as(packet&stop&_&_&Gp&Sp).
assert(LinksPost:Yaw s).
{ refine(Yic9 input ctxt s0 k out sys p s lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab(fun _ _=>True)_
D Out To Child U P Prep ltac:(lia)Layout Link Env Inputs Handle(proj1(proj2 Facts)) (conj Lo EndTx)ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
(fun b0 len O=>or_introl O)Gp Sp _ LinksP).
intros ptr Rd;rewrite To24,Field in Rd;injection Rd as<-.
split;[exact(YiOz start sys target M(Yae _ _ _ D)Rs Name)|].
destruct(YeHA input ctxt s0 k b sys Yax p pl0 target lower D Beacon Pl0 Rs Name ltac:(lia)U P Child)
as(nib&Nib&Below&Above&_).
split;[exact Above|intros other Other;rewrite Nib in Other;injection Other as<-;exact Below]. }
destruct(Yeec p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab tab Group S152 E1)as(h1&a1&H1&Ta&A1&Small).
destruct(YhiX 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab h1 a1
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Ta ltac:(rewrite A1;exact S152)H1(fun _=>Small)Prep)as(Gs&_).
pose proof Gs as(hs& ? & ? & ? &Hs&_&Limit&_);change(w2n hs<=2952790016)in Limit.
assert(CellsF:YdS child)by(apply YkJ;rewrite<-(proj2 Mx);apply(Ycf x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
destruct(Yeef x y child rec Mx Active CurX Bottom Top CellsF EmptyX(or_introl Quiet)Run)as(_&HeapY&_).
assert(Hh:Yo head hs).
{ change(FLOOKUP(globals(Yl head))(strlit "heap_ptr")=Some(ValWord hs));rewrite Eq.
change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord hs));rewrite HeapY,GlX;exact Hs. }
assert(ByteH:be head=be s).
{ destruct(evaluate_invariants _ _ _ _ Prep)as(_&_&Byte&_).
rewrite Byte,(YGc _ _ _ _ At),(YGc _ _ _ _ Rp);reflexivity. }
assert(DomH:memaddrs head=memaddrs s)by(rewrite(proj2 Mh),(proj2(YQ _ _ _ _ Prep Mp));reflexivity).
refine(Y5F s head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _(fun _ _ O=>O)Gs)
(Yn8 head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _(fun _ _ O=>or_introl O)Gh)
hs hs Hs Hh(N.le_refl _)DomH ByteH _ LinksPost).
intros h a0 H0 _ Fit;unfold Yo in H0,Hs;rewrite Hs in H0;injection H0 as<-.
rewrite HeadLow,StoreLow by lia;reflexivity. }
destruct SeedHead as(address&SeedHead).
exists bo,arr,pl,rows,n,bs,cell,tx,log,buf,fence,first,world,item,te,tab,ak.
split;[exact Cat|split;[exact Paid|split;[exact(conj Lo EndTx)|split;[exact J|split;[exact KB|split;[exact Facts|split;[exact Layout|split;[exact Link|split;[exact Links|]]]]]]]]].
split;[exact Work|split;[exact Origin|split;[exact Gap|split;[exact Gaps|split;[exact Gh|split;[exact Ch|split;[exact Ph|split;[exact WarmHead|split;[exact ScanHead|split;[exact Fields|exists address;exact(conj SeedHead(Storage address SeedHead))]]]]]]]]]].
Qed.
End QT9.

Module QcZ3.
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

Import QnJ QH7 QOn Qrx Qje QQ QfJ.

Import QLx QpL QyQ QnQ Qf0.

 
Definition YicV(zs:YAi):YAi:=
fun ad j b n=>zs ad j b n/\16<=n.

Lemma YicW(s:S)hp dir ps rs zs:
YcM s hp dir ps rs zs ->
YcM s hp dir ps rs(YicV zs).
Proof.
intros(H&Name&Low&Bounds&Index& [At Rc Cov Sep Pair Fit]).
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&
(p&m&Hd&L&U) & (q&r&Buf&B&E)).
exists l,data,n,cap;do 8(split;[assumption|]);split.
+exists p,m;split;[split;[exact Hd|lia]|lia].
+assert(Min:16<=Yw0 k)by(destruct k;cbn;lia).
exists q,r;split;[split;[exact Buf|nia]|lia].
- exact Rc.
- intros ad j b n A[Z _];exact(Cov ad j b n A Z).
- intros ad peer j b n A B[Z _];exact(Sep ad peer j b n A B Z).
- intros ad peer i j A B Diff b n p k[Z _] [W _];exact(Pair ad peer i j A B Diff b n p k Z W).
- intros ad j b n A[Z _];exact(Fit ad j b n A Z).
Qed.

Lemma YicX(s t:S)dir hp top parts records zones ws item next:
YhcY s dir ->YaC s ws item ->YaC t ws next ->YpA hp item next ->
YcM s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,Yeo s hp dir parts records zones b n ->
forall a,YB b n a ->memory t a=memory s a) ->
YhcY t dir.
Proof.
intros(h&ps&rs&zs&D&Gap)Before After Step Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yo in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Ys1 s hp dir),(YicV zs);split.
- apply YicW.
refine(Ypj s t hp top dir ps ps _ zs
(YKM s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YGL s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A(Z&Size).
destruct(live_cache_unique t ws next w q After Live)as(-> & ->).
pose proof(A _ _ _ D)as RecordAt.
destruct D as(_&_&_&Bounds&_& [_ _ Cov _ _ Fit]).
destruct(Cov ad j b n RecordAt Z)as(x&m&R&L&U).
destruct(Bounds x m R)as(Low&_).
refine(Step b n ltac:(lia)Size(Fit ad j b n RecordAt Z)_ c k Seg).
intros u l I;exact(Gap ws item Before u l I ad j b n RecordAt Z).
Qed.
End QcZ3.

Module QrH.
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

Import QvL QlD QcZ3 QLx Qir Qbm6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YS6(Live:S->Prop) (s x:S):live_history Live s x ->QbB.driver_prefix s x.
Proof. intros H;destruct H;[constructor|econstructor 2;eassumption]. Qed.

 
Theorem YicY(Live:S->Prop)head dir ceiling high lo owns:
mapped head ->Ye3 dir lo ceiling owns head ->YhcY head dir ->
Yic0 Live head dir ceiling high lo owns ->
(forall x,live_history Live head x ->Yao Yar x=true ->high+1<clock x ->
exists w item,YaC x w item) ->
(forall last,live_history Live head last ->high+1<clock last ->Y5h head(clock last-1)) ->
forall x,live_history Live head x ->Yao Yar x=true ->high+1<clock x ->
YhcY x dir.
Proof.
intros M Cover Seed Writes LiveAt Moves x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(Yhcb head(Yc4 head)dir eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Prefix On Run La Lb).
destruct(LiveAt a P On ltac:(lia))as(ws&item&Cache).
destruct(LiveAt b Hb Again Time)as(w&next&New).
pose proof(YA4 Live head dir ceiling high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)
as(hp&parts&records&zones&index&H&Cap& (h&Dir&_) &Keep).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M(Yck head a Prefix))as Ma.
destruct(Yibz a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof Cache as(_&_&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YV,dec_clock a) (proj1 Ma)eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
refine(YicX a b dir hp top parts records zones ws item next(IH On ltac:(lia))Cache New _
Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
+destruct(classic(Y6W a b ws(Yx item)))as[Change|Same].
*exact(Moves b Hb Time a b Prefix On Run Again ltac:(lia)hp ws item next H Cache New Change).
*pose proof(YgxE a b ws item next Cache New Same)as E;subst next.
intros p len _ _ _ Gap;exact Gap.
+refine(Yap(strlit "bal_accounts")Yhh _(YV,dec_clock a)(proj1 Ma)_ _ _ Run);
vm_compute;reflexivity.
Qed.
End QrH.

Module QcZ4.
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
Import QaA Ql7 QcM Qol Qb4H Qb6 Qqp Qbae Qar QY Qd1 Qah QQ Qfy QpL Qia QN Qaq Qas Qm1 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YicZ {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->
evaluate(epilogue_call,x)=(None,y) ->Yj4 x y ->YIr x y log ->
Yb6 x y bs tx msg fence first ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
YkB y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
exists ws item,YaC x ws item/\YaC y ws item.
Proof.
intros M Before Low Run(_&_&Dom&Mono)Pass Preserve
((ws&item&Gaps&Placed&Live&Rt) &_&_&address&lo&prior&Lower&Rx&Floor&Gap).
pose proof Rt as(_&_&_&_&_&_&_&BT&_).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early/\len=span) \/YnP ws item b len ->
forall a,YB b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(YgXX x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(YIt x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+left;lia.
+destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:YaC y ws item).
{ pose proof Next as(stop&os&fs&wm&Ptr&Align&Bound&_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(Yis x y hp stop ws item Cache Grow _ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(Yrg x y ws bs l u(Yx item)Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold YB,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcZ4.

Module QcZ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import QcM Qol Qah QmT QNQ QQ Qu1 Qac Qfy Qpk QN QdB Qad Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yica {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->evaluate(Ypc,s)=(None,t) ->Yl last=Yl t ->
YkB s bs pl rows n bo arr tx log builder msg fence first ->
YkB last bs pl rows n bo arr tx log builder msg fence first/\
Yb6 s last bs tx msg fence first/\
exists ws item,YaC s ws item/\YaC last ws item.
Proof.
intros M Run E(ws&item&Gap&Placed&Live&Tables).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YNS s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k YlS \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yap k(fun _=>false)_(Ypc,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Ypc=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal(@be 64 F)E)B).
pose proof Live as(h&H&A&Cap&Low&Cache).
assert(Ptr:Yo last h)by(unfold Yo;rewrite Key by(cbn;tauto);exact H).
assert(New:YaC last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(YBS s last h h ws item Cache(N.le_refl _)Dom Byte(Key _(or_intror eq_refl))_).
intros;now rewrite Mem. }
assert(Pass:Yb6 s last bs tx msg fence first).
{ intros owns RT.
refine(YFz s last bs tx msg fence first h h _ RT H Ptr A
(conj(N.le_refl _)Cap) (Key(strlit "bs")ltac:(cbn;tauto)) (Key(strlit "ts")ltac:(cbn;tauto))Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo&hi&L&Forest).
destruct Cache as(_& (_&Slot) &_&Older&_).
exists lo,hi;split;[exact L|].
refine(Yrg s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End QcZ5.

Module QcZ6.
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

Lemma Y9A {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->YbM bs tx log bo arr floor ->Yaw x ->
YfC bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qd1.epilogue_call,x)=(None,ep) ->
Yaw ep/\Yj4 x ep/\Yb6 x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(Y9k x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(conj(Yce x ep Eq Links)(conj(Ymx x ep Eq) (Ya1 x ep _ _ _ _ _ Eq))). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Fe Links)Bounds
(Y79 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_&End&High&Move&_).
split;[exact(Yce last ep Fl End)|].
split.
- exact(Yoy x e ep(Ymx x e Fe)(Yoy e last ep High(Ymx last ep Fl))).
- exact(YeL x e ep _ _ _ _ _(Ya1 x e _ _ _ _ _ Fe)
(YeL e last ep _ _ _ _ _ Move(Ya1 last ep _ _ _ _ _ Fl))).
Qed.
End QcZ6.

Module QcZ7.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qgd QhB QT Qj6 QeZ QBo Qcx QaU QQ Qab QaD Qcu QJ Qac Qmq QcPX Qoy QcJ QiI QN QAM Qay Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yicb {F}(s t:state 64 F)p:
mapped s ->w2n p<scratchStart ->evaluate(Yw5,s)=(None,t) ->
Ycj s ->memory t p=memory s p.
Proof.
intros Ms Below Run(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbC _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
exact(proj2(Ytt en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.

Theorem Yicc {F}(ep t:state 64 F)p lower:
mapped ep ->w2n p<scratchStart ->evaluate(YfL,ep)=(None,t) ->lower<=clock t ->
(forall en r z,reached YfL ep finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
memory z p=memory en p/\Ycj z) ->
memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(YbMQ _ _ _ _ _ _ _ _(reached_root YfL ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg9o _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit)
(eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep&Stack).
assert(Sh:Ycj h)by(change(Ycj(Yl h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End)
(eq_trans(Yicb h last p(path_mapped _ _ _ _ M Caught)Below Hand Sh)
(eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End QcZ7.

Module QcZ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb4H Qb8f Qb8D QY QT Qxs Qth Qb4C QIP Qct.
Open Scope N_scope.
Import alignment.

Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
Yrl x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YQP(w2n tx)prior ->Yaw x ->w2n b+len<=w2n tx ->
YetV x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count&inner&Name&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&Rt&_).
pose proof Rt as(top&os&fs&ws&_&_&_&BT&_&_&_&_&Bs&Ts&_).
assert(Above:forall i tab,w2n i<w2n count ->Yj x(YgQ log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
assert(Field:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(YWa off I)as(spec&Tin&_&Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:YetV x log bs 80).
{ refine(Yf3x x bs pl rows n bo arr tx log address builder msg fence first(w2n tx)
(YS bs pl rows n bo arr tx log builder fence first)bs 80
(ex_intro _ prior(conj Live Floor))Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as<-;left.
pose proof(Above i _ Lt T);pose proof(Yre x h r c k Ready Seg);lia. }
destruct Base as(hp&allrows&rn&H&Al&Lim&N&Gr&_&Targets&_).
rewrite Name in N;injection N as<-.
set(P:=fun tab=>exists i,w2n i<w2n count/\Yj x(YgQ log i)0=Word tab).
destruct(Yf3v P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&i&Lt&T).
destruct(proj1 Gr r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|Log]Seg.
*left;pose proof(Above i _ Lt T);pose proof(Yre x hp r c k R Seg);lia.
*exact(Apart d l c k(or_intror Log)Seg).
+intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End QcZ8.

Module QcZ9.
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
Import Qgd QbR Qar Qa3 QdC QdV Qxs QiC QkU QQ Qb4C Qac QfT QcYq QcZ8 Qb8g Qjh QN Qad Qa5 Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,Yqw s dir(w2n tx)parts records zones index.

Lemma Yicd e w address prior:
mapped e ->Yaw e ->YbM bs tx log bo arr floor ->
Yrl e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YQP(w2n tx)prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor(parts&records&zones&index&Seed)W.
destruct(YKS e w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YTF e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_&_& (_&_&Dom&Mono) &_&Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=Yag false ->
FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(YKS e x bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YTF e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path)as(Mx&_).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(YbG k _(Ybx k 10)journal_body
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x)u _(proj1 Mx)B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))IH). }
pose proof Seed as(hp&Dir& (Pieces&Idx) &Name&Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_&_&_&_&_&_& (p&_&_&_&Ptr&_&Limit&_) &_).
assert(E:p=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top&Pt&Grow&_).
exists parts,records,zones,index.
refine(YOo e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte
(Keys _(or_introl eq_refl))(Keys _(or_intror eq_refl))_).
intros b len Part.
assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(Ync _ _ _ _ _ _ Dir b len P)as(L&Size&End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L&Width&Wide&Content).
destruct(Yha _ _ _ _ _ _ Content L Wide b len S)as(U&Size&End).
exact(conj U(conj Size(conj End(Idx index Name(conj L(conj Width(conj Wide Content)))b len S)))). }
destruct Fit as(L&Size&End&Before).
refine(proj2(Pass b len(fun _=>False)L Size _
(journal_before_transaction e bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;exact End.
Qed.

Lemma frozen_same(a e:state 64 F):
mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->
FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->
FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->
FLOOKUP(globals e)(Yag false)=FLOOKUP(globals a)(Yag false) ->
Frozen e.
Proof.
intros M(parts&records&zones&index&Seed)Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp& (H&_) &_).
assert(He:Yo e hp)by(unfold Yo;now rewrite Ptr).
exists parts,records,zones,index.
refine(YOo a e dir _ _ _ _ _ hp hp Seed M H He(N.le_refl _)Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.

Theorem Yice(a ep:state 64 F)address:
mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YjT a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
Yl8 a bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
YyI a dir(w2n tx) ->
YibT bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds(prior&State&TxFloor)Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp&p&r&z&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_).
destruct Limit as(top&parts&records&zones&Dir&Reads).
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as<-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(YIL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)_ _ _);
rewrite(f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(Yce a e Fe Links)as L.
pose proof(Yicd e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(YKS e w bs pl rows n bo arr tx log buf address msg fence first floor
M L Bounds(YTF e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path))as Mw.
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _ _);
rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts&records&zones&index&Found).
exact(YhbJ en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tx) (w2n tab)
(proj2 Init) (YhbK en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End QcZ9.

Module QcZA.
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

Definition Yicf(en:state 64 F)lower(watch:word 64):=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
YzN f=finish_other ->
(f<>strlit "state_restore" ->f<>strlit "create_finish" ->
YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args) ->
G call ->memory call watch=memory en watch ->G z/\memory z watch=memory call watch.

Theorem Yicg(en z:state 64 F)r lower watch:
mapped en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->Yi06 en bs tx msg fence first ->
YiVV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower ->
Yicf en lower watch ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->memory z watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Calls Other Run Flow Cut Init.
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
assert(Plan:ProofBatch0063.QhT.Ywu Qcx.finish_body en P Qcx.finish_body).
{ refine(YevP Qcx.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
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
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YOk x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YzN f)eqn:Kind.
- left;unfold YOk;rewrite Kind;exact Logic.I.
- left;unfold YOk;rewrite Kind;exact(YfSD en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site(proj1 R)).
- left;exact(Site(proj1 R)).
- exfalso;rewrite(YhIH f Kind)in Here;exact(Yftr en x site args Lex Here).
- right;intros(Rg&Same).
destruct(Other site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body)Kind Site Rg Same)as(Gy&W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx
(YevK x y f args body ls rt o Mx(YqJ _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Pz:P z).
{ refine(Plan _ _ _(lr0 _ _)(Intro en M(conj Init eq_refl))Run _).
destruct r as[[]|];cbn in Flow|-*;auto. }
exact(proj2(Get z Pz)).
Qed.
End Body.
End QcZA.

Module QcZB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition Yich(root:prog 64):=forall q args s ls rt rv z,
reached root entry q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->Yaw call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
YyI call dir(w2n tx) /\
exists address,YjT call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem Yici root:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->YbM bs tx log bo arr floor ->
Yich root ->
YiVQ bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns root entry lower.
Proof.
intros M Base Room Bounds Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcF s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdE7 call z rv Eq Ev)as ->.
exact(conj(Yf9 call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(Yce call(empty_locals call)eq_refl Links)).
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(Limit&address&Live).
pose proof(Yice bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
split.
+destruct(Y1R call z _ Ev)as(last&W&_& ->).
destruct(YibU bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)
as(addr&prior&Seed&Steps).
apply(Yf9 last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YibM bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+exact(proj1(Yf3z call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds
(YetJ call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)Live)Ev)).
Qed.
End Writers.
End QcZB.

Module QcZC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(Yh guestFn_state_restore).

Theorem Yicj root:mapped entry ->
YbM bs tx log bo arr floor ->
Yich entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call owns/\Yaw call ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,YB b len p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links)b len L Size End p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcF s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdE7 call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_&address&prior&Live&Floor).
destruct(Y1R call z _ Ev)as(last&W&_& ->).
destruct(YKS call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds(YTF call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
assert(Below:forall top,Yo call top ->w2n b+len<=w2n top).
{ intros top Q;change(Yo call hp)in H;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len
Live Floor Links End)as Group.
exact(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell).
Qed.
End Writers.
End QcZC.

Module QcZD.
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
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Definition Yick(en:state 64 F)lower(watch:word 64):=
forall site f args x body ls rt r z,
(f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata") ->
lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.
End Body.

Lemma Yicl f:
finish_allow f=true ->YzN f=finish_other ->f<>strlit "state_restore" ->
f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata".
Proof.
unfold finish_allow;rewrite existsb_exists.
intros(g&In&Same);apply bool_decide_spec in Same;subst f.
cbn[finish_names List.map List.In]in In.
repeat destruct In as[<-|In];try contradiction;try discriminate 1;intuition.
Qed.

Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem Yicm initial(ep en:state 64 F)lower base len watch:
mapped initial ->reached QG.entry_call initial YfL ep ->mapped ep ->
reached YfL ep Qcx.finish_body en ->
Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbM bs tx log bo arr floor ->
Yich ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfL ->
YEQ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL ->
Yi06 en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YB base len watch ->
Yick bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
Yicf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)
Low Size High Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+exact(Yici ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfL M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(Yicj ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfL M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi05 en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(YbK _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiVU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0(Yn _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room
(YqJ _ _ _ _ _ At Empty)Enter Body End
(Yi02 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL body _ Inside All)Other R).
+exact(Four site f args x body ls rt o y(Yicl f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QcZD.

Module QcZE.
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
Import QaA Qgd QOu Qar Qd1 QdC QdV QSD Qxs Qb4D QiC QaC QkU QQ Qac QfT QcZ9 Qb8g Qia Qjh QN Qaq QaQ Qad Qa5 Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma Yicn {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor prior:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
Yrl en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->
Yrl last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YetO en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt&items&Next).
exists cnt,items;exact Next.
Qed.

Section RestoreStart.
Context {F:Type}(bs pl rows n bo arr tx log buf dir msg fence first:word 64).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,Yqw s dir(w2n tx)parts records zones index.
Definition Yico(s:state 64 F):=
Frozen s/\exists address,YjT s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).

Lemma Yicp(x y:state 64 F):
mapped x ->Yl y=Yl x ->Yico x ->Yico y.
Proof.
intros M E(Hold&address&Live);split.
- refine(frozen_same tx dir x y M Hold(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_ _ _);
rewrite(f_equal(@globals _ _)E:globals y=globals x);reflexivity.
- exists address;exact(YY4 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live).
Qed.

Theorem Yicq(a ep:state 64 F)frames floor cell packet bytes:
mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
Yl8 a bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YyI a dir(w2n tx) ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
Yico ep.
Proof.
intros Ma Links Bounds(_&_&_&address&lo&prior&Low&State&Floor&_)Packet Limit Epi.
assert(Start:Frozen a).
{ destruct Packet as(hp&p&r&z&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_).
destruct Limit as(top&parts&records&zones&Dir&Reads).
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as<-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }

assert(Seed:Yico a).
{ split;[exact Start|exists address,prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]]. }
destruct(Y9k a ep(proj1 Ma)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exact(Yicp a ep Ma Eq Seed).
- assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(Yicp a e Ma Fe Seed)as(Hold&addr&items&Live&Fit).
pose proof(Yce a e Fe Links)as L.
pose proof(proj1(YKS e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me L Bounds(YTF e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first items Live)W))as Ml.
apply(Yicp last ep Ml Fl).
split.
+exact(Yicd bs pl rows n bo arr tx log buf dir floor msg fence first e last addr items Me L Bounds Live Fit Hold W).
+exists addr,items;split;[|exact Fit].
exact(Yicn e last bs pl rows n bo arr tx log buf addr msg fence first floor items Me L Bounds Live W).
Qed.

Theorem Yicr(x y:state 64 F)floor:
mapped x ->YbM bs tx log bo arr floor ->
Yico x ->Yle x y ->
YyI y dir(w2n tx) /\
exists address,YjT y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros M(BL&LB&BA&AT&_) ((parts&records&zones&index&Seed) &address&prior&Live&Fit) (G&D&B&W).
pose proof Live as(rn&_&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_).
assert(Ptr:Yo y hp)by(unfold Yo;now rewrite G).
split.
- apply(YhbK y dir _ parts records zones index).
refine(YOo x y dir _ _ _ _ _ hp hp Seed M H Ptr(N.le_refl _)D B _ _ _);[now rewrite G|now rewrite G|].
intros b len P a C;apply W.
destruct Seed as(h&Dir&_&_&Ready).
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as<-.
change(w2n hp<=scratchStart)in Max;unfold YB in C.
destruct P as[J|I].
+pose proof(Ync _ _ _ _ _ _ Dir b len J)as(_&_&End);lia.
+destruct Ready as(L&Width&Wide&Content).
pose proof(Yha _ _ _ _ _ _ Content L Wide b len I)as(_&_&End);lia.
- exists address,prior;split;[|exact Fit].
refine(YetK x y hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior
Live _ _ _ _ BL ltac:(lia));try now rewrite G.
constructor;[exact H|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End RestoreStart.
End QcZE.

Module QcZF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam Qaf Qax Qao QJ Qbl QQ QOu QA9 Qbfv Qap QaF Qcx QhB Q7V QN5 QBF QjB QN QT Qac.
Open Scope N_scope.

Definition Yics(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")
|_=>false end.
Definition Yict(f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Local Example no_nested_restore:
forallb(YaG Yics Yict)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Lemma restore_free {F} p(s:state 64 F)q u args:
code s=Yi ->excludes_site Yics Yict p=true ->
reached p s q u ->YN q(strlit "state_restore")args ->False.
Proof.
intros C Check Path Here.
pose proof(YaT Yics Yict no_nested_restore p s q u C Check Path)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
Qed.

Definition Yicu(p:prog 64):=forall {F}(s:state 64 F)child q u args,
mapped s ->YF s child ->YH child ->
reached p s q u ->YN q(strlit "state_restore")args ->Yle s u.

Lemma Yicv p:excludes_site Yics Yict p=true ->Yicu p.
Proof.
intros E F s child q u args M A R Path Call.
exfalso;exact(restore_free p s q u args(proj1 M)E Path Call).
Qed.

Lemma Yicw k sh e p:Yicu p ->Yicu(Dec k sh e p).
Proof.
intros P F s child q u args M A R Path Call.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[contradiction|].
inversion Step;subst;exact(P _(set_var k val s)child _ _ _ M A R Rest Call).
Qed.

Lemma Yicx p t:Yicu p ->excludes_site Yics Yict t=true ->Yicu(Seq p t).
Proof.
intros P Free F s child q u args M A R Path Call.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[contradiction|].
inversion Step;subst.
- exact(P _ _ child _ _ _ M A R Rest Call).
- exfalso;eapply restore_free;[|exact Free|exact Rest|exact Call].
exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
Qed.

Lemma Yicy g p t:Yicu p ->Yicu t ->Yicu(If g p t).
Proof.
intros P Q F s child q u args M A R Path Call.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[contradiction|].
inversion Step;subst;destruct(negb _)in Rest;[exact(P _ _ child _ _ _ M A R Rest Call)|exact(Q _ _ child _ _ _ M A R Rest Call)].
Qed.

Lemma Yicz:Yicu YYX.
Proof.
intros F s child q u args M A R Path Call.
destruct(Ya2 _ _ _ _ Path)as[(_& <-)|(a&x&Step&Rest)].
- repeat split;intros;reflexivity.
- inversion Step;subst;exfalso.
refine(restore_free _(set_locals _ _)q u args _ _ Rest Call);[exact(proj1 M)|].
eapply Yeq;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
Qed.

Lemma Yid0:Yicu YbO2.
Proof.
rewrite create_handler_shape;apply Yicw.
intros F s child q u args M A R Path Call.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)].
{ destruct Call as[Bad _];discriminate Bad. }
inversion Step;subst.
- exfalso;refine(restore_free _(set_locals _ _)q u args _ _ Rest Call);[exact(proj1 M)|].
eapply Yeq;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
- assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as Eq;subst body.
match goal with E:evaluate(_,?en)=(Some(Exception _ ?err),?z) |- _=>
destruct(Ygli en child z err M A E)as(G&D&B&W)end.
assert(Fee:YMH s u0 child).
{ refine(conj G(conj D(conj B _)));intros a H;apply W;intros i I;apply H;cbn in I|-*;tauto. }
rewrite deposit_exception_shape in Rest.
destruct(Ya2 _ _ _ _ Rest)as[(<- &_)|(p&y&Next&Hit)];[contradiction|].
inversion Next;subst.
+pose proof(@Yicz F(set_var(strlit "err")exn(set_locals(locals s)u0))child q u args)as Here.
assert(Mu:mapped u0)by(eapply YQ;[eassumption|exact M]).
assert(Au:YF u0 child)by(unfold YF;change(globals u0=globals s)in G;now rewrite G).
destruct(Here Mu Au R Hit Call)as(G1&D1&B1&W1).
refine(conj(eq_trans G1 G)(conj(eq_trans D1 D)(conj(eq_trans B1 B)_))).
intros a Low;exact(eq_trans(W1 a Low)(Y74 s u0 child R Fee a Low)).
+exfalso;refine(restore_free _ _ q u args _ _ Hit Call);[|reflexivity].
exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)Next)).
Qed.

Lemma Yid1:Yicu Qcx.finish_body.
Proof.
do 11 apply Yicw.
apply Yicx;[change(Yicu Ycr)|vm_compute;reflexivity].
destruct failed_prefix_shape as(First&Snap&Cond).
rewrite First;apply Yicy;[|apply Yicv;reflexivity].
rewrite Snap;apply Yicw;rewrite Cond;apply Yicy;[exact Yid0|exact Yicz].
Qed.

Lemma Yid2:Yicu YfL.
Proof.
apply Yicw.
intros F s child q u args M A R Path Call.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[destruct Call as[Bad _];discriminate Bad|].
unfold YHC in Step;inversion Step;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)finish_decl L)as ->end.
exact(@Yid1 F(set_locals ls(dec_clock s))child q u args M A R Rest Call).
- exfalso;refine(restore_free _ _ q u args _ _ Rest Call);[|reflexivity].
exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
Qed.
End QcZF.

Module QcZG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QcR QbF QaU QQ Q7y QbDE QaE QdW QJ Qp7 Q7s QcJ QarG QN Qaq Qat Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Lemma Yid3(x z:state 64 F)args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n tx ->Ybh x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold YiVT in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev&Active&Placed&Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_&TF&FM&_);lia. }
refine(proj2(Yg88 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(QarG.Ye4a x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg87 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.

Lemma Yid4(x z:state 64 F)args body ls rt r base len watch:
mapped x ->owns base len ->YB base len watch ->w2n watch+8<=scratchStart ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "rollback_child_access")args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Cell Below Enter call Body End Site R.
unfold YiVT in Site.
assert(Nd:bool_decide(strlit "rollback_child_access"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Rd in Site.
destruct(YcF x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).

exact(proj2(YevR call z child rv Mx Ch Ac St Body)watch Below).
*destruct(Site Different R)as(Bs&Tx&Msg&ch&h&ac&sk&Ch&Fr&Access&Links&_).
destruct(YaN YI(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfSY call z bs tx msg fence first owns ch h ac sk rv k Mx Ch Fr Access Links
(proj1(proj1 R))Bs Tx Msg Body Work)as(_&_&Keep&_).
exact(Keep base len watch Owned Cell).
Qed.
End Body.
End QcZG.

Module QcZH.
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

Definition Yid5(u:state 64 F)parent:=
exists previous rest,
Ygq u parent/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
Yct u parent previous/\Y5N u parent previous rest bs tx msg fence first.

Lemma Yid6(x z:state 64 F)args body ls rt r watch:
mapped x ->w2n watch+8<=w2n tx ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "incorporate_child_on_success")args ->
G call ->
memory z watch=memory call watch.
Proof.
intros Mx Low Enter call Body End Site R.
unfold YiVT in Site.
assert(Nd:bool_decide(strlit "incorporate_child_on_success"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Nr:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "incorporate_child_on_success"=strlit "incorporate_child_on_success")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Nr,Rd in Site.
destruct(Site R)as(parent&Active&Placed&Nonempty).
destruct(YcF x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yeva call parent))as[Zero|Other].

- pose proof(proj1(proj1 R))as(hp&os&fs&ws0&Ptr&Al&Max&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj1(Yevb call z parent rv Mx Active Placed Zero Body))watch ltac:(lia)).
- exact(proj2(Nonempty Other)watch Low).
Qed.
End Body.
End QcZH.

Module QcZI.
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
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition Yid7(en:state 64 F)lower:=
forall site args x body ls rt r z,
lreach Qcx.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
G call ->forall parent,YF x parent ->YH parent ->~Yeva call parent ->
Yid5 bs tx msg fence first x parent.

Definition Yid8(en:state 64 F)lower(watch:word 64):=
forall site args x body ls rt r z,
lreach Qcx.finish_body en site x ->YN site(strlit "create_finish")args ->
QJ.entry_call x(strlit "create_finish")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
YiVT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "create_finish")args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.

Definition finish_body_words(s:state 64 F)lower(sel:word 64->N->Prop):=
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a lower ->
L a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->G ep ->
forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
Yi06 en bs tx msg fence first ->Yid7 en lower/\
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->
Yid8 en lower p.

 
Definition covered_finish_inputs(start s:state 64 F)lower sel:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<clock b ->YdD L s a lower ->L a ->forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->
Ye3 dir(w2n arr+128) (w2n tx)sel a ->
(exists pre,QbB.driver_prefix s pre/\Yao Yar pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbR start pre/\
Yi07 pre bs tx msg fence first) /\
YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).

Theorem finish_arm_words start s lower sel:
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YEQ a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
(forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbM bs tx log bo arr floor ->
(forall a,YdD L s a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs start s lower sel ->
finish_body_words s lower sel ->
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->YdD L s a(lower+1) ->
L a ->L b ->Ye3 dir(w2n arr+128) (w2n tx)sel a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin(Ga&Sa)Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:YdD L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames&Head).
pose proof(Y4S _ _ _ _ _ Read)as Keep.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:YjT a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(YibO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi
(YibU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(Yice bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YB in Cell;lia. }
refine(Yicc ep b p lower(YQ _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(Yf9 ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|
exact(Yce ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi08 start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybh a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(Yicg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (YqJ _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:Yich ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfL).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yicq bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yicr bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YQ _ _ _ _ Epi Ma)Bounds Seed0
(YfgA ep site call eq_refl(@Yid2 F ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi02 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfL ep Path(Publish a At Names))as All.
refine(Yicm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YQ _ _ _ _ Epi Ma)HereEn(YqJ _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames ltac:(lia)
(Sizes base len Pick)High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yac _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(Yid3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YB in Cell;lia) (YqJ _ _ _ _ _(Yn _ _ _ _ _ _ ToEn Reach)Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(Yid4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o base len p Mx(Incl base len Pick)Cell Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*exact(Creation base len p Pick LowBase High Cell
site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*exact(Yid6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx ltac:(unfold YB in Cell;lia)Enter Eval End Other Reg).
Qed.
End Driver.
End QcZI.

Module QcZJ.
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
Import Qbz9 QU QjB Qcx Qpt Qap QfN QaF QbQe QOb Qao QJ Qac QcZI QcQY QcQX QcQW QcQC QcQd Qy3 QSR QN Qa2 QY QcQV QcQ4 Qd4 QwB.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Lemma Yid9(en s x:S)site args:
code en=Yi ->reached Qcx.finish_body en Yd4 s ->
lreach Qcx.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args ->
Yl x=Yl s.
Proof.
intros M Visit Lex Call.
pose proof(YiIp en s M Visit)as At.
destruct(Yg99 en x site args Lex Call)as[Arm|Arm].
- destruct(Yg9A en x site args Lex Call Arm)as(sn&mid&ds&v&_&_&_&_&D&_&_&_& -> &_).
rewrite(Yftu en ds s D At);reflexivity.
- destruct Arm as(ds&D&_&_&_& -> &_).
rewrite(Yftu en ds s D At);reflexivity.
Qed.

Theorem YidA(en s:S)child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower:
code en=Yi ->reached Qcx.finish_body en Yd4 s ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
YH child ->w2n child+280<=w2n parent ->
YiJ2 en s child rec parent prev kind message ->
Ygq en parent ->
Yct en parent prev ->Y5N en parent prev rest bs tx msg fence first ->
YiIE en bs tx msg fence first ->
(kind=n2w 2 ->forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->
deposit_effect en mid child parent prev rest bs tx msg fence first) ->
Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M Visit Ev Cur Fc Gap Switch Placed Full0 Resources Roots Create
site args x body ls rt r z Lex Here Enter call Eval End Time Reg p Active Fr Nonempty.
pose proof(Yid9 en s x site args M Visit Lex Here)as Eq.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(p=parent)by(unfold YF in Active,Ev;rewrite G,Ev in Active;now injection Active).
subst p.
assert(Mid:exists mid,Yl x=Yl(Yfj mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first).
{ destruct Switch as[(_&A&_)|(Two&sn&mid&L&Same&K&Ch&Msg&Run&_&Sw)].
- exists en;split;[exact(eq_trans Eq A)|].
split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- exists mid;exact(conj(eq_trans Eq Sw)(Create Two sn mid L Same K Ch Msg Run)). }
destruct Mid as(mid&Sw&Effect).
destruct Effect as((High&Keys) &Transfer&Back).
destruct(YiIo en mid parent prev rest bs tx msg fence first Transfer Back Resources Roots)as(Rm&_).
destruct(YiIG mid x parent prev rest bs tx msg fence first Sw Rm)as(Rx&_).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Sw).
assert(Keep:forall i,i<=232 ->Yj x parent i=Yj en parent i).
{ intros i I;unfold Yj;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
exists prev,rest;split.
- destruct Placed as(b&sp&cap&fp&top&W).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Sw:globals x=globals(Yfj mid parent prev)).
cbn[Yfj set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
- split;[now rewrite G|split;[|exact Rx]].
refine(Ynl en x parent prev Full(eq_trans(f_equal memaddrs Sw)D)_ _).
+intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Sw:globals x=globals(Yfj mid parent prev)).
cbn[Yfj set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
+intros;rewrite Mem;now apply Cells.
Qed.
End QcZJ.

Module QcZK.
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
Import Qbz9 QU QjB Qcx Qpt Qap QfN QaF QbQe QOb Qao QJ Qac QcZI QcQY QcQX QcQW QcQC QcQd Qy3 QSR QN Qa2 QcZJ QbQt Qbft QcZ QQ QY Qaa QaU Qce QbF Qab Qyn QbY QaA Qar QaR Qd4.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.


Theorem YidB(en z:S)child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower r:
mapped en ->YaK en child rec((parent,prev)::rest) ->Ybh en ->
YH child ->w2n child+280<=w2n parent ->
Ygq en parent ->
Yct en parent prev ->Y5N en parent prev rest bs tx msg fence first ->
Y7 en bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->
(forall message,YiQ en rec parent prev(n2w 2)message ->forall sn mid,reached Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->
Yj mid rec 8=panSem.Word prev/\deposit_effect en mid child parent prev rest bs tx msg fence first) ->
Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M(A&R&Sp) (empty&Empty)Fc Gap Out Full Resources Tables Cover Run Flow Create.
assert(Roots:YiIE en bs tx msg fence first).
{ exists owns;split;[exact Tables|split;[apply Cover;left;left;left;auto|split;apply Cover;[left;right;auto|right;auto]]]. }
assert(Link:exists kind message,YiQ en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct r as[result|];[|contradiction].
assert(Returned:((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct result as[| | | |rv|tag ex|evt];try contradiction.
- left;exists rv;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
assert(Keep:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ enough(Dispatch:exists s last,reached Qcx.finish_body en Yd4 s/\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
evaluate(Yd4,s)=(Some result,last) /\Yl last=Yl z).
{ destruct Dispatch as(s&last&Visit&Cur&Exec&Same).
pose proof(proj2(Yb6E s last _(proj1(path_mapped _ _ _ _ M Visit))Exec))as K.
rewrite<-(f_equal globals Same:globals last=globals z),K;exact Cur. }
destruct(decide(kind=n2w 2))as[->|Diff].
- destruct(creation_cut en z child rec parent prev message result(proj1 M)Returned R A Link Run)
as(sn&mid&Path&Eq&K&Ch&Msg&Body&Resume).
destruct(Resume(proj1(Create message Link sn mid Path Eq K Ch Msg Body)))as(s&last&Visit&_&Cur&_&_&_&_&Exec&Same&_).
exists s,last;auto.
- assert(OK:result<>Error)by(destruct Returned as[(v& ->)|(v& ->)];discriminate).
destruct(YgAE en z child rec parent prev kind message result OK R A Link Diff Run)
as(s&last&Visit&_&Cur&_&_&_&_&Exec&Same&_).
exists s,last;auto. }
destruct(YiJ4 en z child rec parent prev kind message result empty M A R Empty Link Returned Run Keep)
as(s&last&Visit&Ev&Cur&_&_&_&_&Switch&_).
refine(YidA en s child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower
(proj1 M)Visit Ev Cur Fc Gap Switch Out Full Resources Roots _).
intros ->sn mid Lex E K C Msg Eval.
exact(proj2(Create message Link sn mid(Yac _ _ _ _ Lex)E K C Msg Eval)).
Qed.
End QcZK.

Module Q7b.
Import Qad.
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
Import QcQF QkP Qbfx QbiQ Q7a Qb6 QbiT Qbyz QY QT QU Qcx QZ Qap QbA4 QaF QQ QJ Qag QCo QcQR QeN Qkm QmS QN Qaq Qbp Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Q3a Q5J QaV QMf QmE.
Import ListNotations.

Definition YidC(en mid:T)child(rec parent prev:word 64)rest bs tx msg fence first:=
(forall a,w2n rec<=w2n a ->Y95 child a ->memory mid a=memory en a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) /\
YeP en mid bs tx msg fence first/\
(forall p r,List.In(p,r)((parent,prev)::rest) ->YhM6 en mid p).

Definition YidD(en mid:T)child(rec:word 64)message bs tx msg fence first(frames:list(word 64*word 64)):=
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
(forall a,w2n rec<=w2n a ->Y95 child a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
YeP x y bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->forall b len,Yev en p b len ->
forall a,YB b len a ->memory y a=memory x a).

Lemma YidE(en mid:T)child(rec parent prev:word 64)rest message bs tx msg fence first:
scratchStart<=w2n rec ->mapped en ->YF en child ->YH child ->
Ycp en bs tx msg fence first((parent,prev)::rest) ->Yaw en ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target/\
w2n child+280<=w2n(message+n2w 32)%w/\YiF en bs tx msg fence first target) ->
YidD en mid child rec message bs tx msg fence first((parent,prev)::rest) ->
YidC en mid child rec parent prev rest bs tx msg fence first.
Proof.
intros Low M A Fr(owns&R&Seg)Links Ret(target&Read&Above0&Held)Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgrN en en mid child message hp M A H Cap Ret)
as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

assert(Pass:Yb6 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y5Y en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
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
as(Wy&Ky&Reg&Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split;[intros q Above Off;rewrite Mem,(Wy q Above Off);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(YiS y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
Qed.
End Q7b.

Module QcZL.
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
Import QaA QkN Qyn QbrX Qbz9 QbzA Qdg Qar QY Qd1 QU QdC Qfb QjB Qcx QcZ Qap QfN QbY QaF QaU QQ QbP QwB QJ Qac QcZI QcZK QrS QlZ QcQY QcQl QcQX Q5n QcQC Q7h QZH Qia Qy3 QeN QaR QN Qba QuA QoN Qct Qae QYE Qd4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QkP QZ QcQU.

Import Q7b.

Import Qgd QbWX Qb4H Qqp QjB Qxs Qb8g QcQl Qb8h Qad.

Import QaR Qaq.

Import Qbfv Q3a Qb8f Q5J Q7a Qb6 Qbyz Qar Qb8 QY QT QU QN5 QdC Q7V QBF QUw Qxw Qap QaF Qpe QkU QQ Qac QcQR QcQk QcQm QeN Qkm Qjh QN Qct QcQo Qbfw Qbfx.

Lemma YidF(origin x y:T)bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):
mapped x ->Yaw x ->YbM bs tx log bo arr floor ->
forall address,YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->YFk x tx log b len) ->
(exists owns,Y7 x bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->owns b len) ->
(exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl y=Yl last) ->
Yj4 x y/\Yb6 x y bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->
forall q,YB b len q ->memory y q=memory x q).
Proof.
intros M Links Bounds address Live Sep Res(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split;[exact(Yoy x e y(Ymx x e Xe)(Yoy e last y High(Ymx last y Ye)))
|split].
- intros O U.
exact(Ya1 last y _ _ _ _ _ Ye O(Move O(Ya1 x e _ _ _ _ _ Xe O U))).
- exact(YiJJ origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames
Xe Ye Live Res Groups Sep).
Qed.

Lemma YidG(x sn y:T)child(rec parent prev:word 64)rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->scratchStart<=w2n rec ->Yaw x ->
YbM bs tx log bo arr floor ->
Ycp x bs tx msg fence first((parent,prev)::rest) ->
YQN x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Ycr,sn)=(None,y) ->
YidC x y child rec parent prev rest bs tx msg fence first.
Proof.
intros M Low Links Bounds(owns&R&Seg) ((address&Live) &Sep)Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgOe sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(YidF x x y bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)
M Links Bounds address Live Sep
(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as((Words&Keys&_) &Move&Park).
split;[intros q Q _;apply Words;change(w2n Yz)with scratchStart;lia|].
split;[exact Keys|split;[intros O U;exists O;split;[exact(Move O U)|intros;assumption]|exact Park]].
Qed.

Theorem YidH(s en z h last t:T)child(rec parent prev:word 64)rest err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yaw s ->YbM bs tx log bo arr floor ->
scratchStart<=w2n rec ->Ycp s bs tx msg fence first((parent,prev)::rest) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl t=Yl last ->
YQN s((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
YidC s t child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fr Act Empty Links Bounds Low(owns&R&Seg)Pre Run Caught Err Handler End((address&Live) &Sep).
destruct(Yglr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJG s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YK6 _ _ _ _ Handler)as(u&Restore&Tail).

destruct(YiJN s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fr Fee Bounds Live)as(L&MoveSep).
destruct(YidF s h u bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)
Mh(Lh Links)Bounds address L(fun p r I b len Part=>MoveSep b len(Sep p r I b len Part))
(ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(Ygls h u Mh Restore))as(High&Move&Park).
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

destruct(YiJG u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
destruct(Ygly s h u t child Fee High Change)as(Words&K0).
split;[intros q Q;apply Words;change(w2n Yz)with scratchStart;lia|].
split;[exact K0|split].
- intros O Q;exists O;split;[|intros;assumption].
exact(proj1(YiJG u t child bs tx msg fence first O Fr Change
(Move O(proj1(YiJG s h child bs tx msg fence first O Fr Fee Q))))).
- intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
Qed.

Import QcK6 QcK5.
Theorem YidI(start x mid ep en z:T)child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result:
Yi06 en bs tx msg fence first ->Yaw en ->mapped x ->YbR start x ->YaK x child rec((parent,prev)::rest) ->
payment_packet start bs tx msg fence first x ->
Yaw x ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first x((child,rec)::(parent,prev)::rest) ->
Yl mid=Yl x ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->mapped en ->
Y7 en bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
evaluate(Qcx.finish_body,en)=(result,z) ->Yaf result ->
(forall message,YiQ en rec parent prev(n2w 2)message ->forall sn mid,reached Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->
Qbfx.returned_deposit en en mid child message ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
Ycp en bs tx msg fence first((parent,prev)::rest) ->
YQN en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
YidD en mid child rec message bs tx msg fence first((parent,prev)::rest)) ->
Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Frames LinksEn M Bank Chain(Full&Floor&Own&Order)Links Geo Storage Mid Call End Me Tables Cover Run Flow Create.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

pose proof(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaM _ _ _ Sub)))). }
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ylv _ _ _ _ _ N p r(or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Ready:YQN x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_&_&_&address&lo&prior&Low&State&Floor0&Gap).
pose proof(proj2(proj1(Yia start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
refine(YiHR x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+refine(YfIn _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(YiJI start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_&_&_&_&High&Transfer).
assert(Resources:Y5N en parent prev rest bs tx msg fence first).
{ refine(YiIF x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&MorePackets&_) &_) &_);exact MorePackets. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Ynl x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfG1 start x child rec parent prev rest(proj1 Full)Chain)as Bk.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yz)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Parked:Ygq en parent).
{ refine(proj1(YfU4 x en child parent prev rest(proj2(proj2(proj2(proj1 Ex))))
ltac:(lia)Bk _ _)).
- intros i I;apply Keep;cbn in I;lia.
- intros key I;apply(proj1(proj2 High));cbn in I|-*;tauto. }
pose proof(proj1(Yh8K start x en child rec _ Bank Chain(YcD _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
refine(YidB en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet bytes owns lower result Me Ce(ex_intro _ empty WordEn)Fc ltac:(lia)
Parked Packet Resources Tables Cover Run Flow _).
intros message Link sn t Path Frame Kind Kid Msg Pre.
assert(Journal:YQN en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yi1h x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)]. }
assert(Done:YidC en t child rec parent prev rest bs tx msg fence first).
{ destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
- assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Frame:memory sn=memory en)).
destruct(Ygm0 Qcx.finish_body en sn t child message Path(proj1 Me)Kind Kid Msg Z Pre)
as(d&done&At&Kid0&Name&F&Branch).
destruct Branch as[(rv&Body&Last)|(err&h&last&Body&Hit&Err&Caught&Handler&Last)].
+assert(Ret:Qbfx.returned_deposit en en t child message).
{ split;[exact Zero|exists d,done,rv;exact(conj At(conj Kid0(conj Name(conj(eq_trans F Frame)(conj Body Last))))) ]. }
pose proof(proj1(proj2 Ex))as(base&cap&top&_&_&Cursor&Limit&_).
refine(YidE en t child rec parent prev rest message bs tx msg fence first
(YcD _ _ _ Ex)Me(proj1 Ce)Fc(proj1 Resources)LinksEn Ret _ _).
{ destruct Frames as(kid&slot&par&Active&Current&_&_&_&kind&pm&Tag&Msg0&Target).
unfold YF in Active;rewrite(proj1 Ce)in Active;injection Active as<-.
rewrite(proj1(proj2 Ce))in Current;injection Current as<-.
rewrite(proj1(proj2(proj2 Link)))in Tag;injection Tag as<-.
rewrite(proj2(proj2(proj2 Link)))in Msg0;injection Msg0 as<-.
exact(Target eq_refl Zero). }
refine(Create message Link sn t Path Frame Kind Kid Msg Pre Ret Fc(YcD _ _ _ Ex)
(proj1(proj2(proj1(YaM _ _ _ N))))_(proj1 Resources)Journal).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Cursor|exact Limit].
+exact(YidH en d done h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
Me Fc(proj1 Ce)WordEn LinksEn Geo(YcD _ _ _ Ex) (proj1 Resources)
(eq_trans F Frame)Body Caught Err Handler Last Journal).
- exact(YidG en sn t child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me(YcD _ _ _ Ex)LinksEn Geo(proj1 Resources)Journal Frame Kind Kid Fail Pre). }
destruct Done as(Words&Keys&Pass&Park).
pose proof(proj1(proj2(proj1(YaM _ _ _ N))))as Gap.
pose proof(YiIi en t child rec Fc ltac:(lia)Words Keys)as Protected.
destruct(YiIn en sn t Me Frame Pre)as(Dom&Grow).
split.
- rewrite<-(proj1(proj2 Link));unfold Yj.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
pose proof(proj1(proj2 Fc))as Roof.
apply Words;[rewrite Yq by lia;lia|].
apply YKY;[exact Fc|left;rewrite Yq by lia;lia].
- exact(conj Protected(YiIj en t child parent prev rest bs tx msg fence first
(YiIk x en root stack child rec parent prev rest bs tx msg fence first N Packets High Transfer)
Protected Dom Grow Pass Park)).
Qed.
End QcZL.

Module QcZM.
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
Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QMf QbQR.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YidJ(watch:word 64)(root:prog 64):=forall x fin hp len v,
reached root entry(Yh guestFn_set_code)x ->
YXQ bs tx msg fence first x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x/\Yaw x ->memory fin watch=memory x watch.


Theorem YidK(last:state 64 F)child r(watch:word 64):
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
YF entry child ->YH child ->
(forall v,r=Some(panSem.Return v) ->Yi00 entry bs tx msg fence first child) ->
YidJ watch(Yh guestFn_create_finish) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->reg entry/\Yaw entry ->memory last watch=memory entry watch.
Proof.
intros M Owned Room Before Active ChildPlaced Targets Publish Run Flow Time Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm&key&Ch&Ms&Cell&Above&Held).
destruct(YgrK entry last child pm ret M Active Ch Ms Run)
as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(proj1(proj1 Init))as(hp&os&fs&ws0&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YgrM c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YYY entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgrJ entry c x child _ Fee Gl High)as(_&Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YXQ bs tx msg fence first x).
{ destruct(Yhzz entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YFz entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(YgG entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(Yty entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
pose proof(f_equal fst Back:memory done_=memory last)as End.
rewrite<-End,(f_equal memory Close:memory done_=memory y),Py.
apply(table_older_words _ _ _ _ Step);pose proof(Fits packet bytes Owned);lia.
- destruct(Yg8a entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch)last child(Some(Exception tag err))M Owned Room ltac:(intros a ->;exact Before)Active ChildPlaced
ltac:(intros v H;discriminate H)Run Flow Time(proj1 Init))as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Registration.

Import QcZI Qp7 QcR Qa2 Qao Qcx.

Lemma YidL {F}(en:state 64 F)lower
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64):
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
YidJ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Qcx.finish_body ->
Yid8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch.
Proof.
intros M Owned Room Before Publish site args x body ls rt r z At Here Enter call Body Flow Time Site R _.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
change(Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw call ->exists child,YF call child/\YH child/\
(forall v,r=Some(panSem.Return v) ->Yi00 call bs tx msg fence first child))in Site.
destruct(Site R)as(child&Active&Placed&Targets).
refine(YidK call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns z child r watch Mx Owned Room Before Active Placed Targets _ Body Flow Time R).
intros u v hp len rv Hit.
exact(Publish u v hp len rv(Yn _ _ _ _ _ _(YbK _ _ _ _ _ _ _ _ _ Path Here Enter)Hit)).
Qed.
End QcZM.

Module QcZN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QT Q1X QU QbG Qjd Qan QQ Qab Q6z QdA QJ QaV Q2g QcZM QvV QcJ QcGB Qaa QN QHJ QG Qad Qct Qae Qaq.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YidM(watch:word 64):=
forall call site fin hp ptr len value,
reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb5 20 owns key) ->reached(Yh guestFn_set_code)call YiD site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiD,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yah owns hp top) ->Yaw site ->
memory fin watch=memory site watch.

Theorem YidN start(watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
w2n YG<=w2n watch ->(exists b n,owns b n/\YB b n watch) ->YidM watch ->
forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb5 20 owns key) ->
Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns/\Yaw call ->memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Before Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links).
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfsq call fin hp len _ _ _ value Mc Ptr Max Len(Yfst start call M Base To)Run)
as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpo call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YG)Mc Init Prefix Ptr H(Ylo _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yaw site).
{ refine(YMA call site bs tx msg fence first hp top owns hp 0(w2n YG)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound High). }
pose proof(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group L)as Keep.
rewrite(f_equal memory Last:memory fin=memory last),Keep.
destruct Before as(b&n&O& (Lo&Hi));pose proof(Fits b n O).
apply Mem;[exact Low|lia].
Qed.
End Hash.

Local Opaque evaluate Yi guestAst.

Theorem history_set_code_word {F}(start en:state 64 F)lower root
(bs pl rows n bo arr tx log buf ws dir:word 64)floor(msg fence first packet stop:word 64)
(protected:word 64->N->Prop) (watch:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
w2n arr+128<=w2n watch ->(exists b n,protected b n/\YB b n watch) ->
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b size,base b size ->protected b size) ->
(forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->
YidM root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide watch) ->
YidJ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yqu x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
exact(YidN root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start watch M Addr Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))Sponge Floor Arr ltac:(lia)ltac:(destruct Before as(b&l&O&C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
Qed.
End QcZN.

Module Q12.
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
Import QaA Qgd Qb8N QbR Qar QY QT QU QdC QbG QZ QaC QQ Qab QdA QJ Qac Qb9 QvV Qb8c QcJ Qb3m QiI Qb8O QiX Qaq QaQ Qad QaW Qct.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem YidO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbM bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yaw s ->reg t/\Yaw t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Mut Query Tab K0 Value R Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&_&_&_&_&Bounds).
destruct(YYa jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)
as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerN s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(After:w2n log+YJ<=w2n tx)by lia.
assert(L:Yaw en).
{ refine(YMA s en bs tx msg fence first h top owns log YJ 0(proj1 R)Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Strong:Yf35 en dst).
{ intros hp row H Eq Ready.
rewrite<-(Nm _(or_introl eq_refl))in Bs;rewrite<-(Nm _(or_intror(or_introl eq_refl)))in Ts.
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h0&other&Heap&Cell&Live).
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as<-.
assert(E:row=other)by(apply(Ya7 en hp hp row other Ready(proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(Yf38 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Yf9 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
split.
{ apply(Yce fin t End).
exact(Yf3s en fin bs tx msg fence first owns false spec dst key val v(proj1 Ren)
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ Ms Visit)T K V(proj1 Query)(proj2 Query)Exec). }
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Q12.

Module QcZO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QU QdC QbG Qjd QQ Qab QbLC QdA QJ QaV QcZN QCo Q12 QcGI QcJ QiI Qaa QN Qaq Qbp QaW Qct.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).

Definition YXo:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->
reached root entry body x ->Ya x(strlit "addr")key ->Yb5 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
Good wide out/\memory out watch=memory x watch.

Lemma history_code_updates:
mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n arr+128<=w2n b ->YB b l watch ->
YXo ->
YidM root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yah owns hash top).
set(reg:=fun st:state 64 F=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfsm site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yty x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YXV hash top hash 32 Al(Ylo _ _) (N.le_refl _)Fit a W). }
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidO x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y4N tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)
ltac:(unfold Y4N;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(_&JB&BA&_);destruct Cell;lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End QcZO.

Module Q3J.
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
Import QaA Qgd Qb8N QbR Qar QY QT QU QdC QbG QaC QgO QQ Qab Qbs QJ Qb9 Qb8U QCo QvV QcJ Qb3m QiI QcGE QiD Qazx QaI Qaq QaQ Qad Qbp QaW Qct.
Open Scope N_scope.

Import alignment.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YidP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbM bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
Yaw s ->reg t/\Yaw t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Tab Key R Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&Gbs&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(Yd0 s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Yecs del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)
as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|split;[exact(Yty s t bs tx msg fence first owns h h(proj1 R)Fr Links)|intros;now rewrite Mem]].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yxi s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YJ)by(apply Cover;left;left;unfold Ybq;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YerN s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
assert(L:Yaw en).
{ refine(YMA s en bs tx msg fence first h top owns log YJ 0(proj1 R)H Next
(proj1 Span)ltac:(right;split;lia) (or_introl Own)Bs Txs Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ FitA Away;apply Older;lia. }
assert(Link:Yf35 en dst).
{ intros hp0 row Heap Eq Ready.
rewrite<-Bs in Gbs;rewrite<-Txs in Ts.
destruct(proj1(proj2(L bs tx Gbs Ts))spec Spec)as(h0&other&Heap0&Cell&Live).
unfold Yo in Heap,Heap0;rewrite Heap in Heap0;injection Heap0 as<-.
assert(E:row=other)by(apply(Ya7 en hp0 hp0 row other Ready(proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(Yhps en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)
Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(Yf9 last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
split.
{ apply(Yce last t Frame).
exact(Yf3Q en last bs tx msg fence first owns spec dst v(proj1 Ren)
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
L Spec Field(path_mapped _ _ _ _ M At)Arg Del). }
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End Q3J.

Module Q3U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QgG Qb2 Qar QT Qb06 QU QbG Qck QQ Qab QJ QbLb Qb8c QcJ QN Qaq Qaz QaQ QaW Qct.
Open Scope N_scope.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F)key:
code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qb06.storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Yf8 ProofBatch0074.Qb06.YedD(fun _=>false)ProofBatch0074.Qb06.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p&u&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(YfuV en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem YidQ {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=YE bs in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
Yaw s ->Yaw t.
Proof.
intros key base reg M Cover Name At Init Run Links.
assert(Own:owns key 64)by(apply Cover;left;left;apply QgG.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y0H en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
refine(Yf3s s t bs tx msg fence first owns false spec dst key(n2w 1)ret(proj1 Init)
ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)
Links ltac:(intro E;discriminate E)_ Cell(path_mapped _ _ _ _ M At)T Key V Fit _ Run).
- unfold tx_rows;cbn[List.In];tauto.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YB;rewrite(Yns key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
End Q3U.

Module QcZP.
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
Import QaA QgG Qgd QgZ Qar QY QT QSg QdC QbG QdI QZ QQ QXM Qab QaV Qac QCo Q3J QvV Q3U QcJ Q3x QiI QXE Qaq Qaz QaQ Qad Qbp QaW QB9 Qct QbKq QbLW QaR QiD Qae.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,((exists region size,owns region size/\YB region size watch/\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgG.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).
assert(Above:w2n arr+128<=w2n watch).
{ destruct Watch as[(region&size&_& (LoW&_) &L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yj s tx 32=Yj en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(Yhpr en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yce s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym3 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Yp3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(Yhpv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YidQ en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(YfuE en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjp u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhpu u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMA u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YW7 en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YidP u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(YfuF en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout Ts Cell Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia|lia].
Qed.
End QcZP.

Module QcZQ.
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
Import QaA Qgd Qar QT QFr QEP QU QdC QbG QQ Qab QdA QJ QaV QCo Q12 QcJ QiI QYR QJ5 Qad Qbp QaW QB9 Qct Qaq Qac QbKq QbLW QaR QiD Qae.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
forall watch,((exists region size,owns region size/\YB region size watch/\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v/\Yaw v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yaw s) /\memory s watch=memory en watch).
refine(YZx en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Yp3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyE en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yx1 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym3 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YidO u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YW8 tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YW8;cbn[List.In];tauto)
ltac:(unfold YW8;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region&size&Held&Piece&Above)|High].
*rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_&JB&BA&_);destruct Piece;lia].
*destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(YfsG en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept).
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End QcZQ.
