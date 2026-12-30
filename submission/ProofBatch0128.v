From Candidate Require Import ProofBatch0081 ProofBatch0095 ProofBatch0085 ProofBatch0090 ProofBatch0054 ProofBatch0120 ProofBatch0034 ProofBatch0080 ProofBatch0014 ProofBatch0001 ProofBatch0000 ProofBatch0066 ProofBatch0121 ProofBatch0039 ProofBatch0007 ProofBatch0127 ProofBatch0124 ProofBatch0125 ProofBatch0082 ProofBatch0091 ProofBatch0058 ProofBatch0089 ProofBatch0094 ProofBatch0011 ProofBatch0073 ProofBatch0057 ProofBatch0040 ProofBatch0047 ProofBatch0055 ProofBatch0061 ProofBatch0035 ProofBatch0024 ProofBatch0072 ProofBatch0025 ProofBatch0002 ProofBatch0059 ProofBatch0126 ProofBatch0067 ProofBatch0086 ProofBatch0093 ProofBatch0100 ProofBatch0077 ProofBatch0005 ProofBatch0045 ProofBatch0006 ProofBatch0071 ProofBatch0078 ProofBatch0056 ProofBatch0021 ProofBatch0023 ProofBatch0004 ProofBatch0046 ProofBatch0096 ProofBatch0010 ProofBatch0003 ProofBatch0051 ProofBatch0068 ProofBatch0012 ProofBatch0037 ProofBatch0038 ProofBatch0064 ProofBatch0083 ProofBatch0065 ProofBatch0032 ProofBatch0052 ProofBatch0013 ProofBatch0063 ProofBatch0102 ProofBatch0019 ProofBatch0060 ProofBatch0076 ProofBatch0123 ProofBatch0098 ProofBatch0084 ProofBatch0101 ProofBatch0062 ProofBatch0092 ProofBatch0049 ProofBatch0122 ProofBatch0114 ProofBatch0026 ProofBatch0097 ProofBatch0044 ProofBatch0111 ProofBatch0104 ProofBatch0029 ProofBatch0036 ProofBatch0053 ProofBatch0028 ProofBatch0018 ProofBatch0041 ProofBatch0009 ProofBatch0070 ProofBatch0069 ProofBatch0020 ProofBatch0022 ProofBatch0074 ProofBatch0088 ProofBatch0099 ProofBatch0087 ProofBatch0103 ProofBatch0119 ProofBatch0108 ProofBatch0075 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QcW3.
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
Import Qh8 QkL QcI QhH QfM Qar Qko Qes Qan Qr8 QaJ QaF Qaj QaD QQ QbO Qku Qai QJ QcW2 Qfm QZe Qid QcUy Qx1 QeN Qkk QN QG.
Import BBCopy QbK.
Import Qn9 Q7i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiWS input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd9 s) ->Yad s ev ->w2n YG<=w2n bs ->Yl3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yom s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n tx ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ t p b len ->YcJ s p b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yrj s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge(e&rr&aa&ak&_&_&_&L)Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yic s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\
Ycf t ws bs/\YaC t ws item).
{ intros address lo items Prev.
destruct(YiWR input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items
D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles(proj2 L)Fetch Run Time GapKey After Work Prev(conj Place Cache))as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiTU s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcW3.
Module QcW4.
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
Import QlS QfM Q2F Qpf QcI Qar QBg Qr8 QaD Qb9 Qfm QZe Qid QeN Qkk Qiv QaI Qm3 Qaq Qas Qae Qa3 Qn9 QaR Q7i.
Open Scope N_scope.
Theorem YiWT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->88<=w2n log ->w2n log+YJ<=w2n tx ->Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycr s bs tx msg fence first frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len/\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->
(forall address lo inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->Yto bs tx msg item ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall r,List.In r inner ->Yaw(YZ item)r) ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\
exists post,Yop t ws post kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg post/\
forall hp,Yo s hp ->YpP hp item post) ->YfG bs pl rows n bo arr tx log buf msg fence first t frames/\Yrj s t.
Proof.
intros builder Head LowLog After(_&Live&_)Res Full Back Read.
destruct Head as((w&i&Gaps&_&OldCache&_) &Loc&High&address&lo&prior&Low&R&Fl&Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(Hp&_&_&_&Tx&Fence&Msg&Bound&_).
assert(Inner:forall r,List.In r inner ->Yaw(YZ item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part)))))Seg).
- left;pose proof(Fl _(Reg r I))as Min.
pose proof(proj1(YIN s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps(Loc ws item Live)Inner)as((nextP& (rn&Data) &Floor) &post& (Placed&Cache) &NewGaps&Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(YiTS s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(YEW t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log YJ LowLog ltac:(vm_compute;congruence)ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns& (h&os&fs&hot&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B) &Areas).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Areas p r I b len Prev0)as(Own&Hi).
destruct(B b len Own)as(Lb&Sz&EndB).
refine(Grow b len Lb ltac:(lia)EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_&_& [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YCS t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya8 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_&p0&v&Hit&Rel)|(Above&w&it&Now&S)].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel))))))Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(YIN s hp r c k Rq Seg)as(Lc&WidthC&BoundC).
pose proof(Fl _(Reg r I))as Min.
assert(Sep:forall d size,YZ item d size ->YV c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)BoundC Sep b len S);[right|left];assumption.
Qed.
End QcW4.
Module QcW5.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qei QbN3 QjF Qe0 QT QtI QzE Qap QaU Qbn QQ QeF Qab Qj0 Qce Qao QJ Qac QN SiteTracker.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yh guestAst.
Lemma YiWU {F}(Q:state 64 F->Prop)(h t x z:state 64 F)ev rec site args body ls rt r v:
(forall a b,Yl b=Yl a ->Q a ->Q b) ->
(forall stmt a b o,Yeh(effect_function YcH 5)stmt=true ->mapped a ->YH ev ->Ya5 a ev rec ->evaluate(stmt,a)=(o,b) ->YaX o ->Q a ->Q b) ->mapped h ->YH ev ->Ya5 z ev rec ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(YQ _ _ _ _ Body Mx)as Mz.
destruct(Yyn YfyH(strlit "get_storage") (Yi guestFn_op_sload)YfyI h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YfyI in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(YmK _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YfyI,mid))as[out last]eqn:Exit.
destruct(YjU _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YN]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold YfyI in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
refine(Frame y t Same(Stack tail entry y result ltac:(vm_compute;reflexivity)Mz Fr St Post _(Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as<- <-;destruct Good.
Qed.
End QcW5.
Module QcW6.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import Q2F QDN QT Qr8 Qap QaD QaU QQ Qce Qao QJ QcW5 QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiWV {F}(h t x z:state 64 F)ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:let Rows:=fun st=>Ybw st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in
let Place:=fun st=>Yop st ws next kb bs pl rows n bo arr tx log builder msg fence first in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->YH ev ->Ya5 z ev rec ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Rows z ->Place z ->Rows t/\Place t/\Qdo.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(YiWU(fun st=>Rows st/\Place st/\Qdo.account_snapshot z st bs tx)h t x z ev rec site args body ls rt r v
_ _ M Fr St Run Good At Here En Body(conj R(conj P(Yjd z bs tx)))).
- intros a b Eq(A&C&Snap);split.
+exact(YcN a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+split;[|exact(YdX z a b bs tx Eq Snap)].
exact(Yrn a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow(A&C&Snap);split.
+exact(YfgJ stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+split.
2:{ pose proof A as(_& (_&_&_&_&_&RM&_) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
refine(Ych z a b bs tx Snap(Y1B a b bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D Byte _)).
intros p _ End _ _;exact(proj2(proj2(Ytj stmt a b ev rec 5 o Check Map Frame Stack E Flow))p End). }
exact(YgMD ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End QcW6.
Module QcW7.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qjp QhH Qxl Q9Q Qbgh QDN QbN0 Qty QbN9 QbN7 QhF Qb5 QT Qr8 Qap QaD QQ Qa6 Qac QN Qaq Qaz Qbv Qae Qb6 QiI QbgV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiWW {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n ws ->Ycf c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Qdo.account_snapshot c t bs tx/\Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
YbG t ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ycf t ws bs/\(Yf9 c tx ->Yf9 t tx) /\
Yb8 c t bs tx msg fence first/\
(forall addr,Ygz c bs addr ->Ygz t bs addr) /\
forall h,Yo c h ->exists top,Yo t top/\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(Ygnf c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)as((e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E) &Records&_&_&Read&Post).
pose proof(YDw c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items(proj1 Order)Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_& (_&_&_&_&_&Te&_) &_).
pose proof Rows as(_& (_&_&_&_&_&Tc&_) &_).
refine(YdX c u t bs tx E _).
refine(Ych c e u bs tx _ _).
- refine(Y1B c e bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Tc(fun _ _ R=>R)D B _).
intros p _ _ _ Safe;apply W;specialize(Safe(proj1 Order)Gap);lia.
- refine(YiTr e u bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 160 52 56 4)_ rv Te(or_intror(or_introl eq_refl))Slot Me T _).
left;exists(YE bs),(n2w 1);auto. }
split.
{ exact(YcN u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E(YfyU e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp(YE bs) (n2w 1)rv
Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
pose proof Re as(_& (_&_&_&_&_&Tables&_) &_).
destruct(YfyQ e u bs tx msg fence first b hp _ _ rv(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Tables(or_intror Slot)Tr H(or_intror Q)T K V Body)as(_&Keep&_&top&Ptr&Grow).
refine(conj Post(conj _(conj(proj2 Records)(conj _(conj Read _))))).
- refine(Yhe c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(Yl t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep(n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_& (_&_&_&_&_&Base&_) &_).
refine(YeO c e t bs tx msg fence first(YJp c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B(fun ptr _ _ Safe=>W ptr Safe))_).
refine(YeO e u t bs tx msg fence first _(Ya4 u t bs tx msg fence first E)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij e bs tx msg fence first base X Tables RX)as Joined.
apply(YdY u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(YfyQ e u bs tx msg fence first b hp _ _ rv Ow
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Me Joined(or_intror Slot)Tr H(or_intror Q)T K V Body)).
- intros h Hp;unfold Yo in H,Hp;rewrite G,Hp in H;injection H as<-.
exists top;split;[change(Yo(Yl t)top);now rewrite E|exact Grow].
Qed.
End QcW7.
Module QcW8.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGo QIx QbN4 Qxl Q2F Q9Q Qbgh QbHl QbHm QDN QbN0 QbHn Qty QT Quw Qvl Qr8 Qap Qh2 QaD QaU Qor QjX QcJz QdE QQ Qa6 Qbb Qfb Qab QdT Qao QJ QcW7 QN SiteTracker Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Definition YiWX {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr(base:word 64):=Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
Yop x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Yf9 x tx/\Ygz x bs addr/\exists hp,Yo x hp/\w2n base<=w2n hp.
Theorem YiWY {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base:let P:=fun u=>YiWX u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YhzR f=true ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec x ->P x ->f<>strlit "get_storage" ->P z/\Qdo.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank(Rows& (Place&Prefix) &Marks&Read&top&Ptr0&Le)Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->P z/\Qdo.account_snapshot x z bs tx).
{ intros G W.
destruct(Ygni x z bs pl rows n bo arr tx log builder msg fence first ws cache kb
K88 KB Order Prefix G D B(or_intror W))as(Keep&_&_&Key&Post).
split.
2:{ refine(Y1B x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ R=>R)D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj(conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+exact(Y7n x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb
K88 ltac:(lia)Before After G D B Early Rows).
+exact(YDw x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(Yhe x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold Yo;now rewrite G|exact Le]. }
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
destruct(YiWW c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items
Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yiv x c fl ev a' b' eq_refl Car)L Order(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Low(proj1(Yrn x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Place Prefix)))K88 KB Before Gap After(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Body)as(Snap&Rz&Post&Pl&LinksZ&_&Key&Grow).
split.
2:{ exact(Ych x c z bs tx(YdX x x c bs tx eq_refl(Yjd x bs tx))Snap). }
destruct(Grow top Ptr0)as(stop&PtrZ&Ge).
refine(conj Rz(conj(conj Pl Post)(conj(LinksZ(proj2(Ygw x c tx msg eq_refl)Marks))(conj(Key addr(YhU x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ(N.le_trans _ _ _ Le Ge)).
+contradiction Get;reflexivity.
Qed.
End QcW8.
Module QcW9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Q0x QIx Qxl QDN QY Qr8 QZ QaD QcW8 QiN Qb53 QN Qaq Qdv Qae QeQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiWZ {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:let P:=fun u=>YiWX u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall k,List.In k Yl2 ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->memaddrs z=memaddrs x ->be z=be x ->
(forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW(Rx& (Place&Cx) &Marks&Read&start&Init&Le).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Hp&A&Lim&BT&TF&FM&MF&FH&_).
assert(Ptr:forall hp,Yo x hp ->Yo z hp)by(intros p H;unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:Ybw z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(YwG x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj(conj _(YxV ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx))
(conj _(conj _(ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(Yhe x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(YgOc x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _)Marks).
intros;apply LowW;lia.
- destruct Read as(hp&q&H&Slot&Row&Size&Pos).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite LowW;[exact(proj2 Slot)|]].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+apply(Yeq x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(YiS x top q b len Row Seg).
unfold YB in Point;lia.
Qed.
End QcW9.
Module QcWA.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import QiX Q2F QbHr QT Qa2 Qr8 Qap QbNM QaD QaU QjX QrR QcJz QdE QQ Qa6 Qfb Qab QdT Qao QJ Qfm QcW6 QcW8 QcW9 Qpf Qb53 QN SiteTracker QEL Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Definition YiWa {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
exists next,Yop x ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\YpP base cache next.
Theorem YiWb {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base:let P:=fun x=>YiWX x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>YiWa x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yto bs tx msg cache ->P h ->mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->P x ->Post z/\Qdo.account_snapshot x z bs tx) ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(o,t) ->Yaf o ->Post t/\Qdo.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>Qdo.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(Rows&_)Prior Dom Byte W.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych h x y bs tx Prior(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x/\Snap x \/Post t/\Snap t).
assert(End:I t).
2:{ destruct End as[((R&Pl&_) &Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(YhzW I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(conj Init(Yjd h bs tx)))Q Run Good)).
- intros x z E D B[(Prior&Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(YiWZ x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior&Path)|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiWZ x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_ws f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[(Prior&Path)|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YCh h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz&next&Pl&LocZ&Step) &ReadSnap).
destruct(YiWV h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items
Before After M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body Rz Pl)as(Rt&Pt&ExitSnap).
split;[|exact(Ych h x t bs tx Path(Ych x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(YiWY h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
exact(conj Data(Ych h x z bs tx Path Step)).
Qed.
End QcWA.
Module QcWB.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import Qij Q0x Qjp Qxl Q2F QbMY QT Qag Qr8 QaJ Qap QaD QaU QQ Qbk Qce QJ Qac Qfm QcWA Qpf QN Qdv.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Theorem YiWc(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:let Post:=fun x=>YiWa x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
eval s Yaq=Some(ValWord(n2w 84)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall h y r,reached YA s(Yi guestFn_op_sload)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sload,h)=(r,y) ->Yaf r ->
(Post y/\Qdo.account_snapshot h y bs tx) /\Ya5 y ev rec) ->evaluate(YA,s)=(None,t) ->Post t/\Qdo.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,Yop t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\YpP base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End/\Qdo.account_snapshot s t bs tx).
assert(KeepQ:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ destruct Result as(Rt&Qt&_);destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En&Snap);exact(conj(conj Rt En)Snap). }
refine(Y8e Q KeepQ YA s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) (reached_root _ _)Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry&next& (Py&Cy) &Gaps&Step) &Snap) &Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych s h t bs tx(YdX s s h bs tx Eq(Yjd s bs tx))_).
refine(Ych h y t bs tx Snap(Y1B y t bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(Yhe y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(YxV ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcWB.
Module QcWC.
Import QaQ QcV5 Qdo QQZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgJ QbNC QGo Qjp QhH QbZ9 Qxl Q9Q QbN0 QbEl Qty QbEj QT QBQ QU Qbc QdI FirstDirectRows Qvl Qr8 Qh2 QaD QQ Qa6 Qbb Qac QcKr QcKs QN Qaq SiteTracker Qaz Qbv QFs Qb9k Qae Qay.
Import Qb6 QiI QbgV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->Ycf c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->Yf9 c tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\
YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ycf mid ws bs/\
Ybw mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items/\
Qdo.account_snapshot c mid bs tx/\Yb8 c mid bs tx msg fence first/\
forall hp,Yo c hp ->exists top,Yo mid top/\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_& (_&_&_&_&_&Rc0&_) &_).
pose proof(proj1 M)as C.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
split;[exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(YhU z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgVF c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi2Y x1 mid bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdH c x1(w2n(YE bs))52)by exact U1.
split.
+refine(Yhe c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*exact(Yi2Z x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items
Mx After Order(proj1 Lx)
(YDw c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
*split.
1:{ refine(Ych c x1 mid bs tx _(YiTt x1 mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 24 52 56 32) "k" (YE bs)Rx ltac:(cbn;auto 8)Mx(YaS _ _ _)Mark)).
refine(Y1B c x1 bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Rc0(fun _ _ W=>W)D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe(proj1 Order)Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h&H&A&Lim&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Hx:Yo x1 hp)by(unfold Yo;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(Yf8P(YdZ 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mx Hx A Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
exists top;exact(conj Ptr Grow). }
refine(YeO c x1 mid bs tx msg fence first(YJp c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1(fun a _ _ W=>U1 a W))_).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij x1 bs tx msg fence first base X Rx RX)as Joined.
apply(YdY mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Yi2Y x1 mid bs tx msg fence first Ow
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Mx Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx)Order(YaS _ _ _)Mark)).
Qed.
End QcWC.
Module QcWD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcF Qas QbA QdB Qaq Qb3 Qag Qarp Qae Qad QU QZ QaH QY QQ QN QT QeW Qgh Qa3 Qfp Qh3 Qg8 Qdy QKc Qcj Qb9.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Theorem YiWd {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:YYS s hp tab size stride a ->YcTj owns tab stride a ->
(forall b n,owns b n ->w2n b+n<=w2n hp) ->
(forall cell,Ycz key size cell ->exists b n,owns b n/\YB b n cell) ->w2n key+size<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n tab ->YkF size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YYS t stop tab size stride new/\YcTj owns tab stride new.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- pose proof(YbWi s t tab(n2w 1)size stride(array_keys a) (array_nodes a) (array_order a) (n2w 0) (YcX a) (Word value)ret M T V
Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Ready).
exists hp,a;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+apply YbcW;[unfold YcX;lia|exact Ready].
+change(0<2<=2*array_half a/\2=2*1);lia.
- assert(L:YG8 s hp tab size stride(YvO owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YG8 t stop tab size stride(YvO owns tab stride)).
{ eapply Ybld;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb)as(Header&_);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as(((_&_&_&_&Small&_) &_) &_).
apply Yblj;[unfold YkF in Width;lia|exact Small|exact Fit| |].
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb& [_ Last]);specialize(Bounds b len Hb);lia.
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb&Own).
destruct(Gap b len Hb)as(A1&B&C&D);unfold Yblh.
pose proof(contained_outside _ _ _ _ _ Own A1);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop&P&Al&Span&R).
destruct(YcTk _ _ _ _ _ _ R)as(new&Contents&S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End QcWD.
Module QcWE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcF Qas QbA QdB Qaq Qb3 Qag Qarp Qae Qad QU QZ QaH QY QQ QN QT Qaxs QcWD Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YiWe(hp:word 64)item next:=forall b len,w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YV b len c k) ->forall c k,YZ next c k ->YV b len c k.
Lemma YiWf hp item:YiWe hp item item.
Proof. intros b len _ D;exact D. Qed.
Lemma YiWg(hp h:word 64)item next:w2n hp<=w2n h ->YiWe h item next ->YiWe hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.
 
Theorem YiWh {F}(s t:state 64 F)hp ws item owns key value ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n ws ->YbX s hp ws item ->Yaw owns item ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yb6 32(YeOU ws owns)key ->Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop arrays,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YbX t stop ws(YdD item arrays) /\Yaw owns(YdD item arrays) /\
YiWe hp item(YdD item arrays) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(YeOV s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)as(stop&arrays&Ptr&Al&Span&Next&Clear&Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_&_&Width&Older&Ready).
destruct Query as(Fit&Cover).
set(regions:=YeOU ws owns).
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(proj2(Yde s hp item _ _ Ready Header))as Room.
assert(Apart:Yaw regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Yde s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun(c:word 64)k=>regions c k \/ (c=b/\k=n)).
assert(Sep:Yaw X item).
{ intros c k d j[R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base&Key&Wide&Contents).
destruct(YiWd s t hp(Yx item)(Yau item)(table_stride item)(table_lanes item)
(table_arrays_at item)X key value ret Contents(proj1(Yfk X item)Sep)ltac:(intros c k[R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c&k&R&Cell);exists c,k;exact(conj(or_introl R)Cell))ltac:(now rewrite Width)H A Limit Base Key eq_refl M T K V Run)as(top&other&_&_&_&New&S).
assert(R:YaB t top(YdD item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_&_&_&_&Actual).
pose proof(Ya8 t stop top(YdD item arrays)(YdD item other)
(YaQ _ _ _ Actual)(YaQ _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(Yfk X(YdD item other))S b n c k(or_intror(conj eq_refl eq_refl))).
Qed.
End QcWE.
Module QcWF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import alignment.
Import Qbe QaB Qnq QY QT QU Qci Qhv FirstDirectRows QAK QQ QdB QFU QaNN QbEb Qao QJ Qah QanC QN Qaq Qas SiteTracker Qae Qa3 Qau Qaxo Qaxs Qad QcF.
Import QbSp QcWE.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Definition YiWi {F}(t:state 64 F)(hp ws:word 64)item:=exists stop next,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\
YbX t stop ws next/\YiWe hp item next.
Lemma YiWj {F}(x y:state 64 F)hp ws item:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YiWi x hp ws item ->YiWi y hp ws item.
Proof.
intros E D B(stop&it&P&S&C&Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold Yo in*;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.
Theorem YiWk {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->YbX e hp ws item ->YaK e hp fp sp ->Ybz hp fp sp ->w2n hp<=w2n Yz ->sourceBase<=w2n ws ->Yaw owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yb6 32(YeOU ws owns)root ->evaluate(Yi guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->YiWi t hp ws item.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yi]in Run.
destruct(YdNU _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yx item))e)in*.
destruct(Ydt9 _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yy n1=Yy e)by(unfold n1,Yy;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yh)by exact Cm1.
assert(Base:YiWi e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply YiWf]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf7(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;apply(YiWj e);[unfold Yy in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydt9 _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Ydl n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaK e2 hp fp sp)by(unfold YaK in*;rewrite Ge2;exact P).
assert(Cache2:YbX e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeOG e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfaK e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yo in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YQ _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yh)by exact(proj1 Mm2).
pose proof(fun Hf=>YaD _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Ydl n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(Ydl n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(Ydl n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yx item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbX e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yo e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(YiWh e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&_&Step&_).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf7(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YQ _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
apply(YiWj z3);[unfold Yy in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(YdD item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(YiWg hp stop item _(proj1 Span)Step))]].
Qed.
End QcWF.
Module QcWG.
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
Import QbMS QbSr QbSv QbSa QbSu QbSq QbSt Qag QRL Qav QaJ Qaj Qai Qcw Q2M Qb8 Qac QanC Qcn Qaa QG Qaxu QcJq QbA QU Qan Qcd QQ Qab QbSo QaWv QJ QN Qas Qaqh QbSm QbHa Qae Qau Qad QcF QbSp Qb3 QdB Qaxs Qaq QcKg QcWF QcWE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiWl {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Yb5 s Yc9 Yc8 YG ->Y3W s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached YxW s YvT e ->Y8 e ->(exists h,Yo e h/\w2n hp<=w2n h/\YbX e h ws item) ->evaluate(YvT,e)=(Some(panSem.Return v),t) ->YiWi t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into(h&f&p&Ar&Ord) (h' &P&Span&C)Run.
unfold Yo in P;rewrite(proj1 Ar)in P;injection P as<-.
pose proof(YgIA s hp ws nib lo hi M(proj1 A)
(proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(YgIF s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(root&R&L&U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun(b:word 64)len=>b=n2w 88/\len=w2n ws+40-88).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yaw X item).
{ intros b len c k(-> & ->)Sg;left;pose proof(proj1(Yde e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len(-> & ->).
pose proof(proj2(Yde e h item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:Yb6 32(YeOU ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold YB;rewrite(YnA root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YiWk e t root h f p ws item X v(path_mapped _ _ _ _ M Into)R C Ar Ord(proj1(proj2 Ord))Low Apart Valid Query Run)as(top&next&Ptr&Grow&Cache&Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(YiWg hp h item next Span Step))]].
Qed.
Theorem YiWm input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys YxW s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->YbX s hp ws item ->YaK s hp fp sp ->Ybz hp fp sp ->Yb5 s Yc9 Yc8 YG ->Y3W s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->evaluate(YxW,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\YbX t top ws next/\YiWe hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgGj s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(YhyZ input ctxt s0 k sys x z lower hp hp ws item v D Sys(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YwO s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(Y8Z _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(YwO z t h ws item Done Cz)(YiWf hp item))].
- assert(Ae:Y8 e).
{ refine(YkO YfhG start e YvT lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yae _ _ _ D)U P _(Yn _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Y8Z _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Yde s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yo e h)by(change(Yo(Yl e)h);rewrite Entry;exact Hz).
destruct(YiWl s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(YwO z e h ws item Entry Cz))))Call)as(top&next&Hy&Grow&Cy&Away).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(Yi22 input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(YwO y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(Y8Z _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(YwO last t fin ws next Exit Cf)Away)].
Qed.
Theorem YiWn input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo s hp ->YbX s hp ws item ->YgIO s ws ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\YbX t top ws next/\YiWe hp item next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaK in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YhyY input ctxt s0 k sys Ycq s D Sys At)as Eq.
destruct(Ydt9 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YxW,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycq s YxW e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y8Z _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y3W e ws lo hi).
{ apply(Ycpg s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YiWm input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys(Yn _ _ _ _ _ _ At Path)U P Work(YwO s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|split;[exact(YwO z t top ws next Frame Ready)|exact Away]].
Qed.
End QcWG.
Module QcWH.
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
Import QZ4 QcI QhH QfM Q2F QbSv QaJ Qd6 Qa6 Qai Q2M QJ Qb8 Qfm QcKh Qpf QcKg QN Qaq Qas QG Qae QcWG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiWo input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Yi25 bs tx msg kb tables in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n msg ->Yak bs tx ->YaC s ws item ->Yfal ws item bs ->
(forall b len,YnZ ws item b len ->YV b len kb 32) ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yaw(YnZ ws item)r) ->YgIO s ws ->Yto bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycf s ws bs ->exists next,Yop t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\YpP hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(Yi26 input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gap&Keep&Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h&H&_&_&Min&Ready).
pose proof(proj1 Lay)as Ptr;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YiWn input ctxt s0 fuel sys s t lower hp ws item ret
D Sys At U P Work Ptr Ready Reader Run Time)as(top&other&Pt&New&Apart).
pose proof Cache as((hp' &Ptr' &Al&Max&_) &_).
unfold Yo in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as<-.
assert(Curr:YaC t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other(proj1 Cache)Curr)as(_& ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End QcWH.
Module QcWI.
Import QcTk Qdo QZ QY.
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
Import QbkV QbSD Q2F Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r Qan Qr8 QaJ Qaj QaD QfX QkZ QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcKm Qfm QcWH Qpf QcKg Qcn Qaa Qbh QN Qaq Qas QG Qae Qb6 Qd6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YiWp input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->Yak bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yto bs tx msg item ->YgIO s ws ->Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall r,List.In r inner ->Yaw(YZ item)r) ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Qdo.account_snapshot s t bs tx/\Yb8 s t bs tx msg fence first/\Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\
exists next,Yop t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\forall hp,Yo s hp ->YpP hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After(Place&Live&Key&Kb&hp&old&fresh&warm&Lay&Sep)Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
split.
2:{ destruct(YiWo input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work ltac:(lia)Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next&Post&Gaps&Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;exact Step. }
destruct Live as(h&Ptr&_&_&Min&WC).
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2P bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyY input ctxt s0 fuel sys Ycq s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YJ)with 16777216;change(YJ)with 16777216 in After;lia. }
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(Ycw s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
assert(Clear:Yaw X item).
{ intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Part)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YV;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+destruct(Sep r I c k b len(or_intror Seg)Part);[right|left];assumption.
- exact(Journal c k Seg). }
destruct(Yi24 input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygg s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ycq,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5L ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9G.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(Ycq,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yhw Ycq s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf5L;cbn[List.In];tauto. }
assert(Cells:forall a,Y7V bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YJ a);[right;auto|exact C].
}
assert(KeepLayout:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_).
refine(YiPl s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply KeepLayout;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row(in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(YZM s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(Ygus s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner
Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End QcWI.
Module QcWJ.
Import QcV7 Qdo Qgl.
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
Import QGo Qjp QhH Qxl QbSX Q2F Q9Q Qbgk Qbgf QDN QbEl QbNO QT QU Qr8 QaJ Qaj QaD QQ Qa6 Qab Qai Q2M Qaf QJ QaV Qb8 Qac Qfm QcKd QcKe QcWI Qpf Qcn QaI QN Qaq Qas QG Qae Qb6 QiI QaA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiWq body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(body=Yi guestFn_get_storage_original \/body=YBs) ->reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+32<=w2n bs ->Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,YZ item u len ->YV log YJ u len) ->
(forall r,List.In r inner ->Yaw(YZ item)r) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Qdo.account_snapshot c t bs tx/\
Yb8 c t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\
exists next,Yop t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\forall hp,Yo c hp ->YpP hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,reached YA sys(Yi guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\
evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached YA sys Ycq before/\evaluate(Ycq,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YZ2 _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yfzl _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(YdX c c t bs tx E(Yjd c bs tx))|].
split;[exact(Ya4 c t bs tx msg fence first E)|].
split;[exact(YcN c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(Yrn c t ws item kb bs pl rows n bo arr tx log builder msg fence first E(conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(YhU c mark bs addr Entry Key)as Rk.
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1w c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaO _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1y input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(RowsB:Ybw before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(YcN marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(Ygnv mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val
Mm L Rk(YcN c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows)A Write)).
}
assert(Place:Ycf before ws bs).
{
apply(Yhe c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yao mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi1v mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
}
destruct(YiWp input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner
D Sys Path U P Work WS Order K88 KB B L(conj Place Cb)Loc Ready RowsB Log Sep Read Time)as((AfterMark&Resume&Rt) &next&Pc&Gaps&Grow).
split.
{ pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
refine(YdX c done_ t bs tx Exit _).
refine(Ych c before done_ bs tx _ AfterMark).
refine(YdX c marked before bs tx Next _).
refine(Ych c mark marked bs tx(YdX c c mark bs tx Entry(Yjd c bs tx))_).
refine(YiTv mark marked bs pl rows n bo arr tx log builder msg fence first addr val(Ycm c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0)_ Mm A Write).
destruct Rk as(h0&row&Hp0&Slot0&R0&Size0& [(Hi&Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(YeO c mark t bs tx msg fence first(Ya4 c mark bs tx msg fence first Entry)_).
refine(YeO mark marked t bs tx msg fence first _(YeO marked before t bs tx msg fence first(Ya4 marked before bs tx msg fence first Next)
(YeO before done_ t bs tx msg fence first Resume(Ya4 done_ t bs tx msg fence first Exit)))).
destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_).
assert(Tables:Yao mark bs pl rows n bo arr tx log builder msg fence first)by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij mark bs tx msg fence first base X Tables RX)as Joined.
apply(YdY marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Ygnu mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))). }
split;[exact(YcN done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(Yrn done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0&Hp&_&Limit&_).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Init:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite Entry;exact H).
destruct(Yhw(Yi guestFn_record_pre_state_read)mark marked(w2n hp)val(proj1 Mm)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top&Ptr&BoundTop).
assert(Top:Yo before top)by(change(Yo(Yl before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End QcWJ.
Module QcWK.
Import QcV7 Qdo Qgl.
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
Import Qjp QhH Q2F Q9Q QDN QbEl Qty QU Qr8 QaJ Qaj QaD QQ Qa6 Qab Qai QJ Qb8 Qfm Qpf QcWC QcWJ Qaa QN Qaq Qas SiteTracker QG Qaz Qbv Qae.
Import Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiWr input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=Yfz in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yf9 c tx ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,YZ item u len ->YV log YJ u len) ->
(forall r,List.In r inner ->Yaw(YZ item)r) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Qdo.account_snapshot c t bs tx/\
Yb8 c t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\
exists next,Yop t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\forall hp,Yo c hp ->YpP hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner
K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)as(mid&last&Lex&End&Exit&Arg&Readable&Prefix&Place&R&FromKey&Early&Grow).
destruct(YiWq YBs input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner
D(or_intror eq_refl)Sys(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)R Log Sep End Cut)as(FromRead&Late&Last&post&Pc&Gaps&Step).
split;[exact(YdX c last t bs tx Exit(Ych c mid last bs tx FromKey FromRead))|].
split;[exact(YeO c mid t bs tx msg fence first Early(YeO mid last t bs tx msg fence first Late(Ya4 last t bs tx msg fence first Exit)))|].
split;[exact(YcN last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(Yrn last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top&Ptr&Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End QcWK.
Module QcWL.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import QIx Q2F Q9Q QbN3 QbHr QbNF QDN QiA QY QT QaJ Qap QaD QaU Qet QjX QdE QQ Qa6 Qai QJ Qb8 Qfm QcWA QcW8 QcWK Qaa QN Qaq Qas SiteTracker QG Qaz Qbv.
Import QbZ8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiWs input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->lower<=clock(snd(evaluate(YA,sys))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word addr ->
(forall u len,YZ cache u len ->YV log YJ u len) ->
(forall r,List.In r items ->Yaw(YZ cache)r) ->let P:=fun x=>YiWX x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>YiWa x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yto bs tx msg cache ->P h ->mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(o,t) ->Yaf o ->Post t/\Qdo.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(YiWb h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base
Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _(Rows&Pl&Marks&Read&hp&H&Bound).
pose proof(proj2(YfyJ h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold YlF;intros;exact Logic.I)Lex Here))as ->.
pose proof(proj1 Links)as(top&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(YgVE h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(Yfyg x addr args body ls rt(Yc2 _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Hit.
destruct(Yrn x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
destruct(YiWr input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items
D Sys(Yn _ _ _ _ _ _ At Hit)U Pair Work WS Before After Prefix Place Loc Order(YhU x c bs addr eq_refl Read)Arg Lo Hi Buffer(proj2(Ygw x c tx msg eq_refl)Marks)
(All _ _(Yac _ _ _ _ Lex))
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Sep Inner Body Cut)as(Snap&_&Rz&next&Pc&Gaps&Step).
split;[|exact(Ych x c z bs tx(YdX x x c bs tx eq_refl(Yjd x bs tx))Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End QcWL.
Module QcWM.
Import QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import QIx Q2F Q9Q Qee QDN Qty QY QT Qag Qko QuH QcKM QUe Qfa Qes Qr8 QaJ Qap QbK Qaj Qa7 Qwo QCC QaD QjX QrR QcJz QdE QQ Qab Qai Qc9 QJ Qb8 Qac Qah Qfm QcWA QcWB QcWL QcL3 QRr Qpf Qaa QN Qaq Qas QG Qaz Qbv Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiWt input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
ws cache kb prior kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->Yba start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yop s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->Yto bs tx msg cache ->
(forall u len,YZ cache u len ->YV log YJ u len) ->
(forall r,List.In r items ->Yaw(YZ cache)r) ->Qdo.account_snapshot s t bs tx/\Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
exists next,Yop t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\forall base,Yo s base ->YpP base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(Yi2u input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb0&Lo&Al&B&Key&Space).
unfold QUe.Yef in Key;rewrite Kb in Key;injection Key as<-.
rename Kb into Key.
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
pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:Yf9 s tx)by(split;apply Marks;cbn;tauto).
assert(Result:YiWa t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp/\Qdo.account_snapshot s t bs tx).
2:{ destruct Result as((R&next&Pc&Gaps&Step) &Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;exact Step. }
refine(YiWc s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp
Fetch Ms Fr Gap(YcE s ev rec St)Before After(proj2 Pl)_ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yol s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yg6 s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yi guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(YiWs input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia)ltac:(lia)Before Buffer After Loc _
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+rewrite Run;exact Time.
+change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
+change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
+refine(conj(YcN s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows)
(conj(Yrn s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj(proj2(Ygw s g tx msg E)Re)(conj(YhU s g bs addr E Read)_)))).
exists hp;split;[change(Yo(Yl g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(YhzX(fun _=>True)g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg(fun _ _ _ _=>Logic.I)_(fun _ _ _ _ _ _=>Logic.I)Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At(Bank&_)En Body Good.
exact(conj(YVV _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good)Logic.I).
Qed.
End QcWM.
Module QcWN.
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
Import Qh8 QkL Qee Qar Qko Qes Qan QaJ QbV QaF QbK Qaj QaD QQ QbO Qai QJ Qac Qfm QcW4 Qkq QcWM Qmq Qid Qj3 QkG Qx1 QeN Qkk QaR QN QG Qcu Qn9 QlX QHx Qb6 QY Q7i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiWu input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->YaM x ev rec tail ->Ynz bs tx msg fence first x ->YoC head bs msg x ->Yl3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yax s ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ t p b len ->YcJ s p b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yrj s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Fetch Run Move Nest X Reserved0 Old Back.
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
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Eq Target)as T.
refine(YiWT s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After(conj Place Cache)Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(Ya4 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(YiWt input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
ws item kb first(n2w 0)address lo items D Site Fetch Run X Fr Gap(proj2 L)U P Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After(conj Place Cache)Prev Loc Sep Inner)).
Qed.
End QcWN.
Module QcWO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qij QcI QGo QbSB Qr3 QbSC Qq8 QY Qag QUe Qes Qcx QaJ QbAa QfQ QaF QbK Qd6 QQ QbO Qbk Qab QJ Qac Q8D QN Qaq QG Qae Qau.
Import Qxl QhH QHf Qfm Qid Qjp Qn9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Import ListNotations.
Theorem YiWv {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:mapped start ->reached QG.entry_call start YA s ->160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y8 s ->Yd9 s ->YjO s bs tx msg fence first ev ->YZ3 msg s((ev,rec)::tail) ->w2n ws+40<=w2n bs ->Yto bs tx msg item ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->evaluate(YA,s)=(None,t) ->Ycf t ws bs/\YaC t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E&_) &_) & (Act&_) &_&L88).
destruct(YuL s ev Buf Arena(Ready ev E))as(H32&H64&Gas&Align&_).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Layout&_).
assert(Storage:YGi s ev l hp(fun a=>w2n a+8<=w2n bs \/exists base len,YnZ ws item base len/\YB base len a)).
{ destruct(YgEr s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 Res Layout)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&_).
pose proof Layout as(_&_&_&F1&F2&F3&F4&F5&_).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,YnZ ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h&Hh&_&_&Ws&C).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
intros b k I;exact(proj2(proj2(Yk3 s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b&k&I&W)];[lia|specialize(Below b k I);unfold YB in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&_).
destruct A as[|(b&k&I&W)];[lia|].
unfold YB in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:YcJ s ev data(8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec(or_introl eq_refl)data(8*cap)Alloc b k Seg High).
unfold YV in Clear;lia. }
destruct(Y5R start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Ptr&Al&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
split.
- refine(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h&H&_&_&Low&C).
pose proof(proj1 Layout)as H0;unfold Yo in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yiz s t hp stop ws item C(proj1 Bounds)_ D B _).
+exact(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Call).
+intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End QcWO.
Module QcWP.
Import QaR QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QbS8 QbSB Qtv Qbcj Qb6 QHf QY Qgq Qes Qcx QaJ QbV QbK QQ QbO Qab QjN Qzt QJ Qac Qah QcRv Q8q Q0Y QlX QHx QeN Qkk QN QG Qae Qau.
Import QcI QhH QfM Qar Qko Qan Qr8 QaD Qfm Qid QcUy QyH QcWO QcRw QbSD Qb4M QoU QgR QaK Qjp Qd6 Qaq QkL QbSA.
Import extra.
Import ListNotations.
Import Qdb Qie Q7i.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiWw input ctxt s0 k(en u:S)root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA en ->160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->YaM en ev rec tail ->Ycr en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->Y8 en ->Yd9 en ->YjO en bs tx msg fence first ev ->Yui en ->w2n log+YJ<=w2n tx ->evaluate(YA,en)=(None,u) ->Yd1 en u ev rec ->YeT en u bs tx msg fence first ->YfG bs pl rows n bo arr tx log buf msg fence first en((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yrj en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(Yjv input ctxt s0 k en D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(Ymz input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&item&W&_&_&Loc&Place&Cache&Sep).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Lay&_).
pose proof Lay as(Ptr&_&Hi&_).
destruct(Yi1a en ev rec tail l Order Chain X)as(Tail&Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(YuL en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
assert(Origin:YgdJ en u ev rec tail l hp).
{ refine(YgdL start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yo x hp)by(change(Yo(Yl x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yj x ev 88=panSem.Word l)by(change(Yj(Yl x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YTR x ev tail)by(change(YTR(Yl x)ev tail);rewrite Eq;exact Tail).
exact(YgEu x ev rec tail l bs tx msg fence first hp more Px Lx(YsI en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold YV in Sep;lia. }
destruct(YiWv start en u root stack ev rec tail l op bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb
M Site Range Fetch N X Buf Arena Ready Res(proj1(proj2(proj2 Old))C)Room Loc Cache Place Call)as(Pl&Li).
split.
2:{ refine(YiTS en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(YiTP en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(YgEv en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items(proj1 Pen)L Res Lay After Ext(Clear C ev rec(or_introl eq_refl)))as Storage.
pose proof(YR9 en u _ Men Fetch(YgEg op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YgEw en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J _).
exact(Y5R start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- intros _ p r I b len Item.
pose proof Origin as(St&_&stop&Top&_).
pose proof(YiLU en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big(YiLj en ev rec tail Chain))as More.
destruct(More ev rec tail(YiLk en u ev rec tail root stack Chain N(proj1(proj1 St))Obs)p r I b len Item)as[Prev|(Fresh&_)].
+left;exact(conj C Prev).
+right;intros base A;unfold Yo in A,Ptr;rewrite Ptr in A;injection A as<-;exact Fresh.
Qed.
Theorem YiWx input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->List.In(w2n op)Ym5 ->eval a Yaq=Some(ValWord(w2w op)) ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YbS start x ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->Y8 x ->Yd9 a ->w2n log+YJ<=w2n tx ->evaluate(YA,a)=(None,u) ->YeT a u bs tx msg fence first ->YhW bs pl rows n bo arr tx log buf msg fence first y/\Yrj x y.
Proof.
intros D start M Site Hit Fetch Begin End Time(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_)
(Full&Floor&Own&Order&Store)Arena Ready After Call Move.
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
pose proof(YEB x a Begin Order)as Oa.
destruct(Yi1a a ev rec tail l Oa C Xa)as(Tail&Big).
destruct(YiLW start a u root stack ev rec tail l(w2n op)bs tx msg fence first
M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready(YsI x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Tail Big(Yyt x a msg Begin Floor)(YA0 x a bs tx msg fence first Begin Own)Oa Call)as(Xu&Obs&NewFloor&NewOwner&Ou).
enough(Post:YfG bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yrj a u).
{ exact(conj(YiRv start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Begin End Time Nest Spill Launch Xu Obs(proj1 Post))(YiTT x a u y Begin End(proj2 Post))). }
exact(YiWw input ctxt s0 k a u root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log buf msg fence first
D M Site Range Fetch Nest Xa C R Ba Aa Ready(YsI x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Oa After Call Obs Move(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))).
Qed.
End QcWP.
Module QcWQ.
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
Import Qjh QbI QaB Qjp Q1O QbVB QhH QHV Qee Qbbl QDN QT QU Qbig Qav Qan Qr8 QaJ Qaj QaD QgB QQ QbS Qc5 Qab Qai QbJ QJ Qb8 Qac QcVu Qfc QgG QnS Qaa QN Qqq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Lemma YiWy input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
mapped start ->reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(YcN a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(Yi guestFn_get_account)s(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YnK s en tx 8 20 key E Phase)as Tx.
pose proof(YnK s en bs 72 20 key E Block)as Bs.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YgaZ input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_& (_&_&_&_&_& (hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
exact(YwG b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc(fun k I=>Ygaw b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
Theorem YiWz input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->let R:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
R s ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->R t/\Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YiWF input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P Run Time Work Sponge key)as Cache.
destruct(Ywn bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:Yd6 s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(Yf5 s bs tx key(proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache(or_introl Pair)Addr Prefix Placed)].
exact(YgLt input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D Root U P Run Time Sponge Before After key(proj1 Pair)(proj2 Pair)Addr Rows).
- split;[|exact(Cache(or_intror Resident)Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
exact(YiWy input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret
D M Root U P Rows Before After Sponge(proj1 Resident)(proj2 Resident)Addr Run Time).
Qed.
End QcWQ.
Module QcWR.
Import Qce QVL QcVs QQZ Qdo QaA.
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
Import QGo Q0x Qjp QhH Qxl Qee QbMY QbgQ QbV8 QDN QT QL9 Qfa Qb0 Qt2 Qan Qr8 QaJ Qap QS1 QFy Qaj QaD QgB QaU Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qb8 Qac Qah QcWQ Qaa QN QkC Q7L QG QEL Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiX0 input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->let R:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->Ycf a ws bs ->C a ->(R u/\Ycf u ws bs/\C u) /\ Qdo.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcE a ev rec St)as Floor.
set(Inv:=fun x=>R x/\Ycf x ws bs/\C x/\Yaz x ev rec/\Qdo.account_snapshot a x bs tx).
assert(Same:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y F(Ry&Place&Cc&Stack&Snap).
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(Yoi x y ws bs F Place)|].
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(YdX a x y bs tx F Snap)].
exact(Yep x y ev rec(f_equal(@Yy _)F)Stack). }
assert(BodyStep:forall h t r,reached YA a(Yi guestFn_op_selfbalance)h ->Yl h=Yl a ->evaluate(Yi guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->Inv t).
2:{ assert(Return:R u/\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u/\ Ya5 u ev rec).
{ refine(Y8e _(YiW9 a bs pl rows n bo arr tx log builder msg fence first)YA a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H&_&_&X&Snap).
pose proof H as(_& (_&_&_&_&_&RM&_) &_).
exact(conj H(conj(conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgLn YA a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl) (reached_root _ _)Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_&L&H&X&_);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(Yjd a bs tx))))))as I.
destruct(YfP bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD YA a h t ev cm target r
Inv At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q))))))Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx(Ry&Place&Cc&Stack&Snap)Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(YfgJ stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(Ytj stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia. }
split;[exact(Yfx7 ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(Ytj stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych a x y bs tx Snap(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(YZo stmt x y ev rec fuel o Check Mx Fr Sx(proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site(mid&Fee&Eq)Arg(Ry&Place&Cc&Q&Snap)Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1(proj1(proj2(proj2(proj2 I))))))Fr Fee Eq)as Outer.
pose proof(Yi5V a h en ev(YRf a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFg ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfp a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(YeX en ev rec Q)as(sp&Sp&Bound&Cap).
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
pose proof(YJy en z ev rec Fr Gap Gk High Q)as Stack.
destruct(YiWz input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items
D Root Site U P Get ltac:(lia)Work Sponge Before After(proj2 EnIx)target(Ylu bs tx msg fence first h en target Pass Key)Arg Ry Cc Place)as(New&Pl&Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(Ych a en z bs tx Snap _))))).
exact(YiTy input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get
ltac:(lia)Sponge(proj2 EnIx)target(Ylu bs tx msg fence first h en target Pass Key)Arg).
Qed.
Theorem YiX1 input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->let R:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->Ycf a ws bs ->C a ->R u/\Ycf u ws bs/\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(YiX0 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items
D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End QcWR.
Module QcWS.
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
Import QkL QcI QhH QfM Qee Qar Qko Qes Qan Qr8 QaJ QbV QaD QbO Qai QJ Qac Qfm Qkq QRr QZe Qmq QcWR Qid QcUy Qj3 QkG QeN Qkk QaI QaR QN QG Qcu Qn9 Q7i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiX2 input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->YaM x ev rec tail ->Ynz bs tx msg fence first x ->YoC head bs msg x ->Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yax s ->lower<=clock t ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ t p b len ->YcJ s p b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yrj s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\
Ycf t ws bs/\YaC t ws item).
{ intros address lo items Prev.
destruct(YiX1 input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items
D U P Site Fetch Run Time(proj1 X)Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiTU s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcWS.
Module QcWT.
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
Import QeZ BBCopy QkL Qdb Qgq Qes QaJ QZ Qba Qap QfQ QbV QbK Qbx Qa1 QbO Qs5 QqQ QJ Qac Qah Qq0 QlX Qie Qid QeN Qkk QN QG QoS.
Import extra.
Import ListNotations.
Import Qn9 QbRD QmH QY Q7i.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiX3(a out:S)ev rec:YH ev ->Ycu a ev rec ->
(forall x,Yed a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->forall b len,YcJ out ev b len ->YcJ a ev b len.
Proof.
intros(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros b len[Del|(l&cap&S0&D&Size&Rest)].
2:{ assert(Keep88:Yj out ev 88=Yj a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as<-.
assert(KeepV:forall i,List.In i[0;8;16] ->Yj out v i=Yj a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(YBY a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiX4(a u:S)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yd1 a u ev rec ->
(forall x,Yed a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ u p b len ->YcJ a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(YaN _ _ _ Nest)as((Fe&Gap&_) &_).
destruct I as[Pair|I].
- injection Pair as<- <-;exact(YiX3 a u ev rec Fe(proj1(proj1(proj2 Xa)))Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(YlG _ _ _ _ _ Nest p r I)as(Above&Fr).
pose proof Ps as(_&Tl&_).
refine(Y1X a u ev p r _ Fr Above(Tl p r I)b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite Yq in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.
 
Theorem YiX5(start head x y a u:S)lower bs pl rows n bo arr tx log buf msg fence first Live Covered(op:word 8):YiLb start head lower bs tx msg fence first Live Covered ->Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YeT a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)Ym5) ->Yd9 a) ->Covered(w2n op) ->YbS start x ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->
(forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaM x ev rec tail ->xinv ev rec tail l a ->Yad a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ u p b len ->YcJ a p b len) ->YfG bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yrj a u) ->YhW bs pl rows n bo arr tx log buf msg fence first y/\Yrj x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_)
(Full&Old&Owned&Order&Store)Rule.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
pose proof(Yhq x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yil start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu&Obs&Keep).
enough(Post:YfG bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yrj a u).
{ exact(conj(YiRv start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Le Nest Spill Launch Xu Obs(proj1 Post))(YiTT x a u y Entry End(proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _(YiX4 a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(Yad(Yl a)ev);now rewrite Entry.
- exact(Yku x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)).
Qed.
End QcWT.
Module QcWU.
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
Import Qee QbgQ QY QL9 Qb0 Qt2 QaJ QZ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah QcKT Qaa QN QkC Q7L QG QkJ Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiX6 input ctxt s0 k lower(a u:S)ev rec l bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yi1C a u ev rec l 71(or_introl eq_refl)Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l(f_equal(@Yy _)E)Pl)as I.
destruct(YfP bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD YA a h t ev cm target r(fun x=>placeP x ev rec l)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>placeP_data x y ev rec l(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx(X&Placement&Log)Step Flow.
exact(conj(YZo stmt x y ev rec fuel o Check Mx Fr(proj1 X)
(proj1(proj2 X)) (proj2(proj2 X))Step Flow)
(YfAu stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Yi5V a h en ev(YRf a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFg ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfp a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeX en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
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
split;[exact Stack|].
assert(Same:forall i,i<=232 ->Yj z ev i=Yj en ev i).
{ intros i Small;unfold Yj;apply High.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End QcWU.
Module QcWV.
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
Import QkL QbXw Qc7M Qee Qgq Qes QaJ Qap QbK Qaj QgB QQ QbO Qbk Qs5 Qab Qai QJ QcPU QcWU QeN Qkk QN Qaq Q7L QG Qad Qan QTG.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Theorem YiX7 input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->YdR s bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first s ev ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YeT s t bs tx msg fence first ->w2n YG<=w2n bs ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Hp&_&Lim&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YiX6 input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T(conj St Place))as Post.
destruct(YiB1 input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_&Obs) &_).
assert(Keep:forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
exact(YiFt input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->forall x,YB b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns&R&O).
destruct(O p r I b len Item)as(Own&Big).
pose proof R as(hp0&_&_&_&_&_&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len Own)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YB in Cell;change(w2n Yz)with scratchStart in Cap;lia).
destruct(YUL s ev rec addr Fr Gap St LowWord)as(Clear&Hand&Live).
refine(YiFt input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(YhZe s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcWV.
Module QcWW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb6 Qdz Qba QbK QcM QaK QbO QJ Qgl Qac Qq0 QcVX Qkk QaI QN QcWV QkG Qmq Qj3 Qkq QRr Qcu Quu Qaz Qee Qan QaR Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiX8(start head:S)lower bs tx msg fence first Live(A B:N->Prop):YiLb start head lower bs tx msg fence first Live A ->YiLb start head lower bs tx msg fence first Live B ->YiLb start head lower bs tx msg fence first Live(fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf[Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.
Lemma YiX9 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yao x bs pl rows n bo arr tx log builder msg fence first/\Yax x) ->YiLb start head lower bs tx msg fence first(fun x=>Live x/\Ynz bs tx msg fence first x/\YoC head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound(_&_&_&Limit&_)Sponge Query Tables x Prefix Enabled TimeX(LiveX&Keys&Targets)a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt&R&Links).
pose proof(Yvn x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail Targets Chain Missing)). }
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiX7 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D U P Site Fetch Run Time X Fr Gap(Yfp x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YfP bs tx msg fence first x a ev Eq Target)Nest _ _ Move Sponge).
- change(Yad(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows&ResTables&All).
exists reservedRows;split;[exact(Ya4 x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcWW.
Module QcWX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb6 Qdz Qba QbK QcM QaK QbO QJ Qgl Qac Qq0 QcVX Qkk QaI QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiXA input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YbO bs tx log bo arr floor ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->
(forall x,Live x ->Yao x bs pl rows n bo arr tx log builder msg fence first) ->YiLb start head lower bs tx msg fence first Live(fun v=>v=93).
Proof.
intros D start(Before&Bo&Arr&Tx&_)Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x(Yck head x Prefix))as(J&Cap).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Gl:globals a=globals x)by exact(f_equal(@globals 64 _)Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiV2 input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap(Ycm x a _ _ _ _ _ _ _ _ _ _ _ _ Eq(Tables x LiveX))Before ltac:(lia)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Nest _ _ Move).
- change(Yad(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya4 x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcWX.
Module QcWY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar Qdz Qan Qba QaK Qai QJ QcVd Qjk Qkq QcVS QcKV QcWW QcWX Qq0 QZe Qie Qid QcL1 Qj3 QkG QaI QaR QN QG Qaz Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiXB(v:N):=(v=93 \/v=71) \/(YiV7 v \/v=84).
Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiXC x:=Live x/\
Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x/\
YhW bs pl rows n bo arr tx log buf msg fence first x.
Definition YiXD x:=YiXC x/\Ynz bs tx msg fence first x/\YoC head bs msg x.
 
Lemma YiXE lower:Yi1H start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YiXD.
Proof.
intros x Past On Time((Lx& (_&_&_&J) &Store) &_)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Eq(Store ev rec tail Chain))as(Owner&Loc&High&Write).
destruct(YiHc a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d))
(fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws&item&W&B&P&_)|(Read&_)].
- exact(Yi2s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(proj1(J Past Lx a Eq))R).
- exact(Read eq_refl).
Qed.
End Steady.
Theorem YiXF input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yax x) ->YiLb start head lower bs tx msg fence first(YiXD start head bs pl rows n bo arr tx log buf msg fence first Live)YiXB.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=YiXD start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(YiX8 start head lower bs tx msg fence first Active(fun v=>v=93 \/v=71) (fun v=>YiV7 v \/v=84)
(YiX8 start head lower bs tx msg fence first Active(fun v=>v=93) (fun v=>v=71)
(YiXA input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal(fun x H=>proj1(proj2(Tables x(proj1(proj1 H))))))
(YiX9 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(YiXC start head bs pl rows n bo arr tx log buf msg fence first Live)D U P Bound Geo Front Query(fun x H=>Tables x(proj1 H))))
(YiX8 start head lower bs tx msg fence first Active YiV7(fun v=>v=84)
(YiV8 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _)
(YiUx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _(YiXE start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&Base&_&_&Act&Core&_).
exact(conj Base(conj Act Core)).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&_&_&_&Act&_);exact Act.
Qed.
End QcWY.
Module QcWZ.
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
Import QcI QfM QOZ QbUs Qar QaD Q7i QhD QvA Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiXG {F}(s x y:state 64 F)ws item:YaC x ws item ->YaC y ws item ->Yrj s x ->Yrj s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.
Lemma YiXH(s x y:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yln x y ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yrj s x ->Yjc y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_&item&address&inner& (Place&Prefix) &_).
pose proof Prefix as((hp&H&A&Cap&_) &_).
destruct Op as(G&D&Byte&K).
refine(YiXG s x y ws item(proj1 Prefix)_ Prior).
refine(proj1(proj2(YgLP x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _))).
- unfold Yo;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End QcWZ.
Module QcWa.
Import QcVs Qgl Qdo QQZ QaA Qxq.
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
 
Theorem YiXI(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first address lo:let builder:=BuilderKeyBuffer buf in
let I:=fun x:state 64 HostMemory.HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qdo.account_snapshot s x bs tx in
eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall h y r,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->I y/\Ya5 y ev rec) ->evaluate(YA,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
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
destruct Found as(y&SF& ((prior& (rn&inner&Data) &Bound) &Snap) &Stack).
pose proof Data as(_&_&_&_&RM&_).
pose proof(Ycm y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(YfxA bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After(dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (YiW9 s bs pl rows n bo arr tx log builder msg fence first)s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(YcN y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After SF(ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];split;[exact(conj Rz(YdX s y z bs tx SF Snap))|exact(Yh7 y z ev rec(f_equal(@Yy _)SF)Stack)])Call)as((next& (count&RowsNext) &LowNext) & (_&Finish) &_).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End QcWa.
Module QcWb.
Import QOZ Qbb.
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
Theorem YiXJ(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r(J:state 64 HostMemory.HostMemory->Prop):let I:=fun x=>(Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj h x) /\J x in(forall x y,Yln x y ->J x ->J y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52 ->J x ->J y) ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgKT h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op((Pre&Motion) &Aux);split;[|exact(Operand x y Op Aux)].
exact(YiXH h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre&Motion) &Aux).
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
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z(conj G(conj D(conj B _)))Aux).
intros a EndA;apply S;intro Bad;pose proof(Yur ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia. }
destruct Eff as[S|W].
+refine(YiXH h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)Motion).
*intros a EndA;apply S;intro Bad;pose proof(Yur ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(Ygni x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split;[|exact(YiXG h x z ws item(proj1 Prefix)(proj1 Post)Motion)].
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
End QcWb.
Module QcWc.
Import Qdo QQZ QaA QcWb Qxq Qr8 QOZ Qbb.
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
Theorem YiXK(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:let J:=fun x:state 64 HostMemory.HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qdo.account_snapshot h x bs tx in
let I:=fun x=>(Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj h x) /\J x in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YiXJ h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _
M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
pose proof Op as(_&D&B&W).
refine(Ych h x y bs tx Snap(Y1B x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(Yyr x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items
Before After Op(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
refine(Ych h x y bs tx Snap(Y1B x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe(proj1 Order)Gap);lia. }
assert(Post:Ybw y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items).
{ destruct W as[Early|Block].
- exact(Y7n x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items kb
K88 ltac:(lia)Before After G D B Early(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(YDw x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items(proj1 Order)Gap After G D B Block(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End QcWc.
Module QcWd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qb6 Qty QEP Qar QhF Qb5 QT Qap QaD QQ Qa6 QcW7 QhD QN Qaz Qbv Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiXL(c t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yjc c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yrj origin c ->Yrj origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof(proj1(Yla c ws bs item(proj1 Prefix)Place))as Low.
destruct(YiWW c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner
M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)as(_&Next&Cache&Placed&_&Keep&_).
split;[|intro origin;exact(YiXG origin c t ws item(proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End QcWd.
Module QcWe.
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
Import Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YiXM(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:let builder:=BuilderKeyBuffer buf in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yrj origin x ->Yrj origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(YiXL e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X
Mx Fr Name(All site x Lex) (Yiv x e fl ev c d eq_refl Car)L Order
Low Fit Before Gap After Run _).
exact(YBA x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
Qed.
End QcWe.
Module QcWf.
Import Qdo QQZ QaA.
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
Import Qjp Quw Qvl Qh2 QdE Qab Qao QJ QcJh QvA QcWd SiteTracker.
Import Qb6 Qty QEP Qar QhF Qb5 QT Qap QaD QQ Qa6 QcW7 QhD QN Qaz Qbv Q7i QcWZ Qxq QcWe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YiXN(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:let builder:=BuilderKeyBuffer buf in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall address lo,YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YjM z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qdo.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros address lo Live.
destruct(YVa x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior& (rn&items&Facts) &Bound).
destruct(YBA x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as(_&item&_&_& (Place&Current) &_).
pose proof(proj1(Yla e ws bs item(proj1 Current)Place))as Small.
destruct(YiWW e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items
Mx Fr Name(All site x Lex) (Yiv x e fl ev c d eq_refl Car)L Order Current Small Place
Low Fit Before Gap After(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Run)as(Snap& (next& (count&Result) &Floor) &_).
split;[|exact(Ych x e z bs tx(YdX x x e bs tx eq_refl(Yjd x bs tx))Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End QcWf.
Module QcWg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjp Qb6 QbTq QbTt QbUE QbTu QDN QT Qcc Qap QaD Qet QAK QdE QQ Qa6 Qao QeI Qac QcKj QcKY QcKz QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YiXO {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb origin in
I h ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->I(set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,Yl z=Yl u ->I u ->I z).
{ intros u z E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
- split;[exact(YdO u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcN u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(Yi1R u z bs tx msg fence first origin(Ya4 u z bs tx msg fence first E)Q). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Whole:YlF opcode h I YZ1).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Ready.
apply(Move z(Yl z)eq_refl).
unfold YZ1 in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd Visit))Ev)as E.
destruct(YIl h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yi1S bs pl rows n bo arr tx log builder msg fence first kb origin u z
Low Fit Order Gap After G D B _(proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(Yi2k h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin
q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move(Yl x) (set_locals ls(dec_clock x))eq_refl(proj1(YgJy h x I site args(proj1 M)(Move h(Yl h)eq_refl Init)Whole Lex Here))).
Qed.
End QcWg.
Module QcWh.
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
Import Qjp QhH QbZ8 Q9Q QbTq QbTr QbEl Qty QiA QY QT QU QaJ Qap QaD QdE QQ Qa6 Qai Qao QJ Qb8 Qac QcKm Qfm QcKw QcKn QcKi QcWg QcKq QcKj QcKY Qaa QN SiteTracker QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YiXP input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yto bs tx msg cache ->mapped h ->Yf9 h tx ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ycf h ws bs ->w2n kb+128<=w2n ws ->w2n(YE bs)+64<=w2n log ->Y6s h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->YA6 h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd) ->lreach opcode h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->body=Yfz/\
Ya(set_locals ls(dec_clock x))(strlit "addr")target/\
Yf9(set_locals ls(dec_clock x))tx/\
Ygz(set_locals ls(dec_clock x))bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(Yi2R h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(Yi2e input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW
ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u YoR read_args ol Visit ltac:(split;reflexivity)))Lex Call En)as(-> &Addr&Post&_).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(YMd h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
destruct(Yi28 h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YoR read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Arg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
apply(YhU z _ bs target E).
apply(Yi2d z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(Yi2X input ctxt s0 k lower sys(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value
D Sys(Qaa.Yn _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Arg(YiXO h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u YoR read_args ol Visit Called)
(Clear u YoR read_args ol Visit Called)Read Cut).
Qed.
End QcWh.
Module QcWi.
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
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QU QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg Qae Qad Qawq Qm3 Qcp.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YiXQ {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:mapped s ->YFS s tx floor log kb address lo items hp outer registry count ->88<=w2n log ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->YB b len x ->memory t x=memory s x.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)Low Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&Floor&Each&_) &_).
pose proof(YP4 s hp outer(Yx outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun(d:word 64)n=>(d=log/\n=YJ) \/ (88<=w2n d/\24<=n/\w2n d+n<=w2n log)).
assert(JSize:24<=YJ)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d/\24<=n/\w2n d+n<=w2n hp).
{ intros d n[[-> ->]|(Min&Sz&End)];lia. }
assert(Log:owns log YJ)by(left;auto).
assert(Group:forall r,YaP s hp r ->w2n log+YJ<=w2n(Yx r) ->Yc1 s hp owns[r]).
{ intros r Tr Bound;split;[|intros q u[<-|[]][<-|[]];congruence].
intros q[<-|[]];split;[exact(proj1 Tr)|].
intros d n c k[[-> ->]|(Min&Sz&End)]Seg.
- exact(YeKq s hp r log YJ Tr Bound _ _ c k(conj eq_refl eq_refl)Seg).
- exact(YeKq s hp r d n Tr ltac:(lia)_ _ c k(conj eq_refl eq_refl)Seg). }
destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(YgtJ s t hp log outer target kb ret owns[]M H Base Al Fit J Cap Ro Q Table Addr(Group outer Ro Floor)ltac:(intros q[])Bounds Log K Miss Run)as(stop&row&src&Pt&Aligned&Grow&Eq&_&New&_&_&Gt&Unique&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
- destruct(Each r I)as(Tr&Earlier&Above&_).
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns[]M H Fit J Cap Tr Q Pair K(Group r Tr Above)ltac:(intros q[])Bounds Log Run)as(stop&row&Pt&Aligned&Grow&Eq&_&_&Gt&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
Qed.
End QcWi.
Module QcWj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QY QU QLu QMU Qr8 QZ QaD Qax0 QQ Qb9 QcTk QcWi Qdo Qayc QaI QaR QN Qaq Qas QEg Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiXR {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->88<=w2n bs ->w2n bs+80<=w2n log ->Qdo.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_).
pose proof State as(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Group0&ND&_).
destruct(YiXQ s t tx floor log kb address lo items hp outer registry count target ret
M State ltac:(lia)Addr K Table Query Run)as(endhp&_&_&_&Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiPl s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(Slab bs 80);try lia.
unfold YB;rewrite Yq by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgoN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
+destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
destruct(YgtJ s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply YrU;split;[exact InA|].
destruct(YeZP s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(txRow&InTx&CellTx&_).
rewrite(proj2 Slot)in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite<-List.app_assoc in ND.
exact(YeYt old(fresh++warm)peer txRow ND InOld(List.in_or_app _ _ _(or_introl InTx))).
+destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&Peers).
exact(Peers peer b0 size a(List.in_or_app _ _ _(or_intror InA))Seg Cell).
Qed.
End QcWj.
Module QcWk.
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
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QU QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg Qae.
Import panProps.
Import Qij QcI QhH Qn7 QEP Qag QY Qc7x QcWi Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiXS {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->88<=w2n log ->w2n bs<=w2n log ->YaC s ws item ->Ycf s ws bs ->
(forall b len,YZ item b len ->YV log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->YaC t ws item/\Ycf t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(YiXQ s t tx floor log kb address lo items hp outer registry count target ret
M State Low Addr K Table Query Run)as(stop&Pt&Al&Grow&Earlier).
pose proof(YhaU s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X
RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(Yla s ws bs item Live Place)as(Min&End).
destruct Live as(h&H&_&_&Base&R).
pose proof State as(_&_&_& (_&_&_&_&Hp&_) &_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(Yiz s t hp stop ws item R(proj1 Grow)_ Dom Byte _).
+exact(Yar _ _(proj1 ws_pointer_after_init) (YqD,s) (proj1 M)eq_refl _ _ Run).
+intros b len x Part Cell.
destruct(Yk3 s hp ws item Base R b len Part)as(Lb&Size&_).
destruct(N.lt_ge_cases(w2n log)(w2n b+len))as[Large|Small].
*destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x(High b len Seg Large)_ Cell).
destruct(Gap b len Seg);[right|left];assumption.
*exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l&u&Lo&P).
pose proof R as(_& (_&Slot) &_&Room&_).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(Yrr s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws(w2n bs-w2n ws)x Min ltac:(lia)ltac:(lia));unfold YB;lia.
Qed.
End QcWk.
Module QcWl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaI Qbjp Qbji Qbjr Qbjs QbTa QU Qr8 Qt6 QaD QQ QaR Qas QEg.
Open Scope N_scope.
Theorem YiXT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->mapped s ->YFS s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Y7 t bs tx msg fence first X/\exists next,Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\
(forall q,List.In q next ->Yaw X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(Ygtg s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(Ygtf s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(Ygtb s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
RX State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Yf8 registry p ->exists q,List.In q next/\Yx q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QcWl.
Module QcWm.
Import QEP QcWj Qdo.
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
Import QcI Qhe QbZd QhH Qbji Qxl Qb6 QbUa QDN QY QU Qr8 QaD QQ Qah Qb9 QcWk QcWl QcJj QaI QaR Qaq Qas Qawr QEg QaQ Qae Qbq QaW Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
 
Theorem YiXU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item(lo:N):
(forall h,Yo s h ->lo<=w2n h) ->mapped s ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X ->
(forall q,List.In q items ->Yaw X q) ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->Yao t bs pl rows n bo arr tx log builder msg fence first ->YaC s ws item ->Ycf s ws bs ->
(forall b len,YZ item b len ->YV log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->Qdo.account_snapshot s t bs tx/\YaC t ws item/\Ycf t ws bs/\
Y7 t bs tx msg fence first X/\
exists next,Ybw t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\
(forall q,List.In q next ->Yaw X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(YDf s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)R0)as R.
destruct(YhyF s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(Ya4 s en bs tx msg fence first Entry X RX)as RE.
assert(RF:Yao fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya4 t fin bs tx msg fence first(eq_sym Exit)_ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_&_&_& (_&_&_&_&H&_) &_).
apply Lower;unfold Yo;rewrite<-(f_equal(@globals 64 _)Entry:globals en=globals s);exact H. }
assert(Query:eval en YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ en hp outer target).
{ intro Miss.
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
}
split.
{ destruct(Yla s ws bs item Live0 Place)as(Low&Fit).
refine(YdX s fin t bs tx Exit _).
refine(Ych s en fin bs tx(YdX s s en bs tx Entry(Yjd s bs tx))_).
exact(YiXR en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
RE Away Me Re Selected Ad K T Query Update ltac:(lia)B). }
destruct(YiXS en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item
RE Away Me Re Selected Ad K T Query Update ltac:(lia)ltac:(lia)
(Yqc s en ws item Live0(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(Yoi s en ws bs Entry Place)Gap High)as(Curr&Placed).
split;[exact(Yqc fin t ws item Curr(f_equal(@Yy _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(Yoi fin t ws bs Exit Placed)|].
destruct(YiXT en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X
RE Away Me Selected B ltac:(lia)A Ord Buf HighLog Ad K T Query Update RF Re)as(Own&next&Rows&Sep).
split;[exact(Ya4 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(YcN fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(YDf fin bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QcWm.
Module QcWn.
Import QcV9 Qdo Qcn Qae.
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
Import QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem YiXV input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(lo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->Yba start ws ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,Yo s h ->lo<=w2n h) ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,YZ item b len ->YV log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->Qdo.account_snapshot s t bs tx/\YaC t ws item/\Ycf t ws bs/\
Y7 t bs tx msg fence first X/\
exists next,Ybw t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\
(forall q,List.In q next ->Yaw X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply Links;rewrite<-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YhM s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(YcN s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(Yrn s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place&Prefix).
assert(Mode:account_key_phase true account tx target/\YeW account bs target \/Ye6 account tx 8 20 target/\Ye6 account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)
(YdO s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)). }
destruct(YiTm input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys(Qaa.Yn _ _ _ _ _ _ FromSys At)U P Read ltac:(lia)Work Sponge target Mode Arg Prefix Place)as(Placed&New).
pose proof(proj2(YiU8 input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after/\Yk6 account after bs tx msg fence first(fun _ _=>True) /\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca(YdO s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhaR(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(YgaZ input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(Yca after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgJl input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Rc). }
split;[|right;exact Pos].
exact(YhaQ(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Ta). }
destruct Both as(Ra&Pass&Pos).
destruct(Pass X(Ya4 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,Yo en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp&_&_&_&H&_&Lim&_).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold Yo;rewrite<-(f_equal(@globals 64 _)Entry:globals account=globals s);exact H. }
destruct(Yhw(Yi guestFn_get_account_optional)account after lo v(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hp(conj H(conj Bound Lim)))Read)as(top&Pt&Enough&_).
unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Frame:globals en=globals after)in Ptr.
rewrite Ptr in Pt;now injection Pt as<-. }
destruct(YiXU en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item
lo EnFloor Me Re B L Ad K Ox Pos Tail(Ya4 after en _ _ _ _ _ Frame X RaX)Away Ord Buf(Ya4 t fin _ _ _ _ _(eq_sym Exit)_ RM)
(Yqc after en ws item(proj1 New) (f_equal(@Yy _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))
(Yoi after en ws bs Frame Placed)Disjoint Track)as(Slookup&Live&Pl&Own&next&Result&Gap).
split.
{ refine(YdX s fin t bs tx Exit _).
refine(Ych s account fin bs tx(YdX s s account bs tx Entry(Yjd s bs tx))_).
exact(Ych account en fin bs tx(YdX account after en bs tx Frame Sacc)Slookup). }
split;[exact(Yqc fin t ws item Live(f_equal(@Yy _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(Yoi fin t ws bs Exit Pl)|].
split;[exact(Ya4 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(YcN fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.
Theorem YiXW input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->Yba start ws ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,YZ item b len ->YV log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->YaC t ws item/\Ycf t ws bs/\
Y7 t bs tx msg fence first X/\
exists next,Ybw t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next/\
(forall q,List.In q next ->Yaw X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(YiXV input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(w2n tx)D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top&_&_&_&Pt&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,Pt;rewrite Pt in H;injection H as<-;lia.
Qed.
End QcWn.
Module QBv.
Import Qdo QQZ QaA.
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
Import QlS QcI Qhe Qb6 Qfo Qar QT QU Qan QaJ QaD Qs4 Qn5 Qai QJ Qb8 QeI QcWn QhD QaI QaR QG Qcu Qad QY QcKY Q7i QcWZ QN QbNk QbEm Qxq Qr8 Qt6 Qas Qb9 QBg.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qae.
Local Opaque guestAst.
 
Lemma YiXX {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first(w2n tx)L ->YjM s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists keep,Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep/\
forall q,List.In q keep ->List.In q L.
Proof.
intros(prior& (rn&A) &_) (other&Live&Floor).
destruct(Yg0c s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L A))Live)as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct(Yfar small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
*intros q Hit;exact(Each q(Sub q Hit)).
*intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
*intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem YiXY input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address(lo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->Yba start ws ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall h,Yo s h ->lo<=w2n h) ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->YjM t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qdo.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YnZ ws item b len).
assert(RX:Y7 s bs tx msg fence first Full).
{ refine(Yej s bs tx msg fence first Full _(Yij s bs tx msg fence first _ _ RT(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiXX s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)as(keep&Start&Sub).
destruct(YiXV input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo
D Sys FromSys Work U P Lower Start RX(fun q Hit=>Away q(Sub q Hit))Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap&_&_&_&next& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End QBv.
Module QcWo.
Import Qdo QQZ QaA QBv Qxq.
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
Import Q2F Q9Q Qb6 QbEl Qty QEP Qar QT QU Qr8 QaJ QaD Qa6 Qai QJ Qb8 Q7i Qfm QcWK Qpf QcWJ QhD QvA QN Qaq Qas QG Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiXZ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yi guestFn_get_storage_original \/
(body=Yfz/\w2n(YE bs)+64<=w2n log/\Yf9 c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Yjc c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,YjM c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->YjM t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qdo.account_snapshot c t bs tx) /\
Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,Yop c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yto bs tx msg item ->Ybw c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall r,List.In r inner ->Yaw(YZ item)r) ->Qdo.account_snapshot c t bs tx/\Yb8 c t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\
exists post,Yop t ws post kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg post/\forall hp,Yo c hp ->YpP hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_&item&active&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(active=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(YiXX c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)as(keep&Start&Sub).
assert(Clear:forall r,List.In r keep ->Yaw(YZ item)r).
{ intros q I b len u size Seg;exact(Sep q(Sub q I)b len u size(or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap&_& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read(w2n tx)i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(YiTN c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)L Init Read).
- destruct Init as(_&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(Clear:forall r,List.In r inner ->Yaw(YZ item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_&_&it&Pc&_&Grow).
exact(YiTS c t ws item it(proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner(Place&Prefix)Loc Rows Log Sep.
pose proof(Yla c ws bs item(proj1 Prefix)Place)as(_&Bound).
destruct Choice as[->|(-> &Gap&Links&Sk)].
+exact(YiWq(Yi guestFn_get_storage_original)input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D(or_introl eq_refl)Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 ltac:(lia)Rows Log Sep Run Cut).
+exact(YiWr input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.
Theorem YiXa body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yi guestFn_get_storage_original \/
(body=Yfz/\w2n(YE bs)+64<=w2n log/\Yf9 c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Yjc c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(YiXZ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End QcWo.
Module QcWp.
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
Theorem YiXb(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in
let I:=fun x=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj s x in
eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->I y/\Ya5 y ev rec) ->evaluate(YA,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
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
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Motion) &Stack).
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
assert(PC:YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+intros name A;apply Keys;apply in_or_app;now left.
+rewrite(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 M)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(YiXG s y t ws item(proj1 Prefix)(proj1 PC)Motion)].
split;[exact(Yi0 y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj(conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(Yhe y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End QcWp.
Module QcWq.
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
Import alignment.
Import QT Qax QaN Qj0 Qao Qjq SiteTracker QbUb.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Definition no_setter:=excludes_site(fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma YiXc {F} p(s:state 64 F)q u args:lreach p s q u ->YN q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in*;cbn[excludes_site]in IH;try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.
Fixpoint setter_tail(p:prog 64):option(prog 64):=if YgKw p then Some p else match p with|Dec _ _ _ b=>setter_tail b|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b|Seq a b=>if no_setter a then setter_tail b else None|_=>None end.
Lemma YiXd {F} p:forall(s x:state 64 F)q args,setter_tail p=Some YgKy ->lreach p s q x ->YN q(strlit "set_storage")args ->caller_path YgKw YgKy x p s/\
q=panLang.Call(Some(None,None))(strlit "set_storage")YgKx.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=YgKy ->lreach a s q x ->YN q(strlit "set_storage")args ->caller_path YgKw YgKy x a s/\
q=panLang.Call(Some(None,None))(strlit "set_storage")YgKx).
{ intros a s x q args ->Lex Here.
destruct(YeD _ _ _ _ _ Lex)as[[->_]|[L|(u&_&L)]];[contradiction| |].
- destruct(YeQJ _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? &Bad&_)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(YiXc _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;try discriminate Check.
all:try(destruct(YgKw _)eqn:Mark in Check;
[apply(f_equal(fun o=>match o with Some v=>v|None=>YgKy end))in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all:try discriminate Check.
- destruct(YlZ _ _ _ _ _ _ _ Lex)as[[->_]|(v&E&Sh&L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_dec;eassumption||reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(YeD _ _ _ _ _ Lex)as[[->_]|[L|(u&A&L)]];[contradiction|exfalso;exact(YiXc _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_seq;eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(YgU _ _ _ _ _ _ _ _ Lex)as[[->_]|(b&ls&rt&v&u&E&Run&Sh&Rt&L)].
+destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_bind;eassumption||reflexivity|exact Eq].
Qed.
Lemma YiXe:setter_tail(Yi guestFn_op_sstore)=Some YgKy.
Proof. vm_compute;reflexivity. Qed.
End QcWq.
Module QcWr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k YqG)(functions guestAst)&&keeps_key k YqG after_block_read)YwN=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yh.
Import QIX QzO Qxm QiN Qcp QaI.
End QcWr.
Module QcWs.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QGs QUe Q8D Qqj QU Qaf Qaww Qawv Qbm Qaa Qac QY QbUb QaH Qaw.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
End QcWs.
Module QcWt.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QGs QUe Q8D Qqj QU Qaf Qaww Qawv Qbm Qaa Qac QY QbUb QaH Qaw.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Import QcWs QaY QjF QgG Qx3.
Local Opaque guestAst.
Definition YiXf:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End QcWt.
Module QcWu.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 Qxm QnQ QeH Qag QIX QFd QAD Qay Qax3 QcWr QDk QiQ Qcy QgG QuU QgK Qa7 QaV Qof Qeb Qbm QEH Qkn QaZF Qcz.
Import SourceSemantics.
Import Qsh QbT Qai Qan Qaj QaZ QcU.
Local Opaque guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QaR Qav QcWt Qak QaG QaL QeY Qx3.
Lemma YiXg {F}(s t:state 64 F)frame ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->evaluate(YiXf,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(YaSx _ _ _ _ _ _ s t ret C(proj2 YaSz)Run)as(rv&u&Pc&Finish).
pose proof(YjL _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in*end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold Yi in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcO _ _ _ _ _ _ Pc)as(v&Write&Return).
destruct(YtR _ _ _ _ Write)as(value&V);destruct(YA8 _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbK _ _ _ _ _ _(YdC en _ frame 0 Ev)V Write)as(_&_&Keep).
destruct(Ybl _ _ _ _ Write)as(_&G).
pose proof(YjL _ _ _ _ Return)as Exit.
assert(E:Yl t=Yl v)by exact(eq_trans Frame Exit).
split;[change(globals(Yl t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(Yl t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End QcWu.
Module QcWv.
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
Import QjF QT QaL Qak QaF QaU Qx3 Qfb Qaf Qao QJ Qgl Qac QcWq QgG Qbh QaI QN SiteTracker QcWu QbUb QcWt Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Lemma YiXh {F}(h x z y:state 64 F)site args body ls rt v r:code h=Yh ->evaluate(opcode,h)=(r,y) ->Yaf r ->lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists ret u fin,r=Some(panSem.Return ret) /\Yl u=Yl z/\
code u=Yh/\evaluate(YiXf,u)=(Some(panSem.Return ret),fin) /\
Yl y=Yl fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(YiXd _ _ _ _ _ YiXe Lex Here)as(Path&Eq).
subst site;destruct Here as(_& <-).
pose proof(YP _ _ C _ _(Yac _ _ _ _ Lex))as Cx.
destruct(evaluate(YgKy,x))as[out fin]eqn:Tail.
destruct(YjU _ _ _ _ _ Path _ _ Tail)as(last&Eval&Exit).
rewrite Run in Eval;injection Eval as<- <-.
unfold YgKy in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs&Args&Look&Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(YiXf,u)=(r,fin))in Tail.
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(YjE(YiXf,u)Cu ltac:(vm_compute;reflexivity)_ _ Tail exn eq_refl).
Qed.
Lemma YiXi {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:Yl u=Yl z ->code u=Yh ->evaluate(YiXf,u)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->YF fin ev ->scratchStart<=w2n ev ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yao z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(YaSx _ _ _ _ _ _ u fin ret C(proj2 YaSz)Run)as(rv&endpc&Pc&Finish).
unfold Yi in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcO _ _ _ _ _ _ Pc)as(v&Write&Return).
pose proof(eq_trans(YjL _ _ _ _ Finish)(YjL _ _ _ _ Return))as Eq.
change(globals(Yl fin)=globals u);rewrite Eq;exact(proj2(Ybl _ _ _ _ Write)). }
unfold YF in Act;rewrite G in Act.
destruct(YiXg u fin ev ret C Act Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ycm u z bs pl rows n bo arr tx log builder msg fence first(eq_sym U)_).
pose proof(Ycm t fin bs pl rows n bo arr tx log builder msg fence first(eq_sym T)Tables)as Post.
pose proof Post as(hp&old&fresh&warm&Ptr&A&Bound&_).
refine(YVH fin u bs pl rows n bo arr tx log builder msg fence first hp hp
Post Ptr _ A(conj(N.le_refl _)Bound)_ _(eq_sym D)(eq_sym B)_).
- unfold Yo;rewrite<-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End QcWv.
Module QcWw.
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
Import QlS QcI Qhe Qb6 Qfo Qar QT QU Qan QaJ QaD Qs4 Qn5 Qai QJ Qb8 QeI QcWn QhD QaI QaR QN QG Qcu Qad QY QcKY Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem YiXj input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->Yba start ws ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yrj origin s ->Yrj origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM(RT&item&address&inner&Cache&Gaps&Disjoint&High&Rows&Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YnZ ws item b len).
assert(RX:Y7 s bs tx msg fence first Full).
{ refine(Yej s bs tx msg fence first Full _(Yij s bs tx msg fence first _ _ RT(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiXW input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item
D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint(fun b len Seg _=>or_intror(or_intror Seg)))as(Live&Placed&Own&next&Result&Gap).
split;[|intro origin;exact(YiXG origin s t ws item(proj1 Prefix)Live)].
split;[exact(Yej t bs tx msg fence first X Full Own(fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_&Sep&KeyGap&_).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(Yej t bs tx msg fence first _ _(Yij t bs tx msg fence first _ Full RM Own)_).
intros b len[Part|Part];[now left|right;now right].
Qed.
Lemma YiXk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:Yi1O s bs pl rows n bo arr tx log builder msg fence first kb(fun addr _=>w2n tx+72<=w2n addr) ->forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros(_&prior&addr&lo&inner&Floor&reg& (rn&_&_&Dir&_) &_)p At.
destruct Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End QcWw.
Module QcWx.
Import Qdo QQZ QaA QBv Qae Qxq.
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
Import Qjh QbYb Qhe QbZ8 Qb6 QbZN QiA Qar QY QT Qan QaJ Qap Qm5 QaD QgB QQ Qs4 Qn5 Qai Qao QJ Qb8 QeI QcKj QcKY QhD QvA QcWw Qaa QaI QN SiteTracker QG Qad.
Import Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiXl input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yao z bs pl rows n bo arr tx log builder msg fence first ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,(forall hp,Yo x hp ->lo<=w2n hp) ->YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YjM z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qdo.account_snapshot x z bs tx) /\
Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yrj origin x ->Yrj origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time RM Bundle.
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
split.
{ intros address lo Lower Live.
destruct(YiXY input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo
D Sys(Yn _ _ _ _ _ _ Path Visit)Work U Pair(YiXk x bs pl rows n bo arr tx log builder msg fence first kb Input)Room Low B L Addr Key ModeKey Run Time RM Lower Init(YVa x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next&Snap).
exact(conj Next(Ych x s z bs tx(YdX x x s bs tx eq_refl(Yjd x bs tx))Snap)). }
exact(YiXj input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws
D Sys(Yn _ _ _ _ _ _ Path Visit)Work U Pair(YiXk x bs pl rows n bo arr tx log builder msg fence first kb Input)Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.
Theorem YiXm input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yao z bs pl rows n bo arr tx log builder msg fence first ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yrj origin x ->Yrj origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(YiXl input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End QcWx.
Module QcWy.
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
Import QcI Qmd QT Qax Qco QbL QcG Qfl QfE Qao QJ Q7i QaS QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Definition YiXn(p:prog 64):bool:=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/f=strlit "get_storage_original")
|_=>false end.
Local Example store_floor_checks:forallb(YaG YiXn writer_family)(functions guestAst)=true/\
YjY[]opcode=true/\Yhm opcode=true/\
excludes_site Yl1 Ymb opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YiXo {F}(s x:state 64 F)low site f args:code s=Yh ->YaJ low(globals s) ->reached opcode s site x ->YN site f args ->(f=strlit "get_storage" \/f=strlit "get_storage_original") ->YaJ low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table&Marks&Pure&NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Hit;try contradiction;destruct Hit as[->_];discriminate Off. }
refine(Ynf opcode s low Code NoReset YiXn Table Marks Pure Init site x At _).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];destruct Name as[->| ->];reflexivity.
Qed.
Lemma YiXp {F}(s x y:state 64 F)site f args ws mid:code s=Yh ->reached opcode s site x ->YN site f args ->
(f=strlit "get_storage" \/f=strlit "get_storage_original") ->FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YaC x ws mid ->Yrj s x ->Yrj x y ->Yrj s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h&Ptr&Rest).
pose proof A as(h0&P&Al&Cap&Data).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(YiXo s x(w2n hp)site f args Code(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))At Call Name)as(h1&PH&Low&_).
unfold Yo in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Eq:w=ws).
{ destruct Data as(_&K&_).
destruct Rest as(_&_&_&Kx&_).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size(N.le_trans _ _ _ Bound Low)
(First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End QcWy.
Module QcWz.
Import Qdo QQZ QaA Qce QaU QcWa QcWc QcWf Qxq Qae.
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
Import Q7i QcWy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YiXq input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->Yw2 lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycr s bs tx msg fence first frames ->w2n YG<=w2n bs ->Yao t bs pl rows n bo arr tx log builder msg fence first ->
(forall h site x args,reached YA s opcode h ->lreach opcode h site x ->YN site(strlit "set_storage")args ->forall hp,Yo x hp ->low<=w2n hp) ->YjM s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low ->
(YjM t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low/\Qdo.account_snapshot s t bs tx) /\
((forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t frames/\Yrj s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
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
pose proof(YJa s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia)Cache)as Init.
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
enough(Branch:forall h z r,reached YA s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl z) ->
((Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames) /\Yrj s z) /\P0 z/\Qdo.account_snapshot h z bs tx) /\
Ya5 z ev rec).
{ split.
- refine(YiXI s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low
Fetch Ms Fr Gap(YcE s ev rec St)Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_&Post&Snap) &Stack).
exact(conj(conj Post(Ych s h z bs tx(YdX s s h bs tx E(Yjd s bs tx))Snap))Stack).
- intro Back.
destruct(YiXb s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames)Fetch Ms Fr Gap(YcE s ev rec St)Before After Name(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q))Run)as(Post&Motion).
split;[|exact Motion].
refine(YiLm t bs pl rows n bo arr tx log buf msg fence first frames ws kb(Yn0 s frames)Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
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
refine(YiXi y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ RuntimeEnd).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcE s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames) /\Yrj h z) /\P0 z/\Qdo.account_snapshot h z bs tx).
{ destruct Post as((Out&Motion) &LiveZ);exact(conj(conj Out(YiTT s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(YiXK h z ev bs pl rows n bo arr tx log buf msg fence first kb ws(Yn0 s frames)lower r addr0 low
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yac _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here((Pre&Prior) &LiveX&SnapX)En RunY EndY.
set(BundleY:=Yjc y bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames)).
assert(Still:BundleY/\ (forall origin,Yrj origin x ->Yrj origin y) ->BundleY/\Yrj h y).
{ intros(R&T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/f=strlit "get_storage_original") ->
((forall ad lo,YjM(set_locals ls(dec_clock x))bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->YjM y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\Qdo.account_snapshot(set_locals ls(dec_clock x))y bs tx) /\
BundleY/\Yrj x y) ->(BundleY/\Yrj h y) /\P0 y/\Qdo.account_snapshot h y bs tx).
{ intros NameF(Next&R&Transfer).
split.
2:{ destruct(Next addr0 low(YVa x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry&Sy).
exact(conj Ry(Ych h(set_locals ls(dec_clock x))y bs tx(YdX h x(set_locals ls(dec_clock x))bs tx eq_refl SnapX)Sy)). }
destruct Pre as(_&nowitem&_&_& (_&Prefix) &_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wsx&_).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Name. }
exact(conj R(YiXp h x y site f args ws nowitem(proj1 Mh)
(Yac _ _ _ _ Lex)Here NameF(eq_trans Wsx(eq_sym Wsh)) (proj1 Prefix)Prior Transfer)). }
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+refine(YiXM h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item(Yn0 s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY).
+destruct(YiXN h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item(Yn0 s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry&Sy).
exact(conj Ry(Ych h x y bs tx SnapX Sy)).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi28 h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(YiXZ(Yi guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(Yn0 s frames)D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames)Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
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
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part)))]. }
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
+intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part))). }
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
assert(Join:((forall ad lo,(forall hp,Yo x hp ->lo<=w2n hp) ->YjM x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->YjM y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\Qdo.account_snapshot x y bs tx) /\
BundleY/\ (forall origin,Yrj origin x ->Yrj origin y)) ->(BundleY/\Yrj h y) /\P0 y/\Qdo.account_snapshot h y bs tx).
{ intros(Next&Old);destruct(Next addr0 low(LowAt h site x args At Lex Here)LiveX)as(Ry&Sy).
exact(conj(Still Old)(conj Ry(Ych h x y bs tx SnapX Sy))). }
apply Join;refine(YiXl input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first(Yn0 s frames)addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After _ RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre).
refine(Yi2H h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(YiXP input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(YiXZ Yfz input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(Yn0 s frames)D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames)Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|split;[|exact(Yjd h bs tx)];exact(YVa s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_& ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(YBA s h bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames)Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem YiXr input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->Yw2 lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycr s bs tx msg fence first frames ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->w2n YG<=w2n bs ->YeT s t bs tx msg fence first ->YfG bs pl rows n bo arr tx log buf msg fence first t frames/\Yrj s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_&_&_&addr0&low&prior&_&R&_).
destruct(Regions(YS bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more&Rt&Sub).
refine(proj2(YiXq input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0
D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge(Yej t bs tx msg fence first _ more Rt Sub)_(ex_intro _ prior(conj R _)))Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End QcWz.
Module QcX0.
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
Import Qh8 QkL Qee Qb6 Qar Qes Qan Qn9 QaJ QbV QaF QbK Qaj QaD QQ QbO Qai QJ Qac Qkq QlX Qmq QHx Qid QcWz Qj3 QkG Qx1 QeN QaR QN QG Qqu Qcu Q7i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiXs input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->YaM x ev rec tail ->Ynz bs tx msg fence first x ->YoC head bs msg x ->Yl3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yax s ->lower<=clock t ->Yw2 lower s ev rec ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ t p b len ->YcJ s p b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yrj s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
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
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfP bs tx msg fence first x s ev Eq Target)as T.
refine(YiXr input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End QcX0.
Module QcX1.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qh8 QkL Qee QDN Qar Qgq Qes Qan QaJ QbV QaF QbK Qaj QaD QQ QbO Qs5 Qab Qku Qai QJ Qac QtZ Qkq QcKi QcK9 QlX QcVQ QZe Qmq QHx Qid QcL1 QcKk Qj3 QkG Qx1 QcL0 QcJr QiI QeN QaR QN QG Qqu Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiXt input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->YaM x ev rec tail ->Ynz bs tx msg fence first x ->YoC head bs msg x ->Yom s ->Yl3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yax s ->lower<=clock t ->Yw2 lower s ev rec ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e&rr&aa&ak&_&_&_&L).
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
- exact(Yuj head x bs tx msg fence first ev owns Query Rt(Yuk head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in*.
assert(Clear:Yi03 s msg((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old))Reserved0 ws it Live p r I base len(or_introl Rel)). }
assert(Source:Yi2l s bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))).
{ destruct Old as(Cache&Loc&High&Write).
assert(Access:QtZ.YiHW bs pl rows n bo arr tx log builder msg fence first s((ev,rec)::tail)85).
{ refine(YiHc s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc(fun _=>Clear) (fun _=>Reserved0)_).
intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap0).
exists address,lo,prior;refine(conj(N.le_trans(w2n log) (w2n tx)lo ltac:(lia)BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws&it&W&Low&Place&Case)|(_&Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor&kb&address&lo&inner&Guard&Rows).
exact(Yi2r s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _
W Low Place ltac:(lia)Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(Yi2N input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfP bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)Sponge Before After(Yi2o input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive Links(YfP bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)Journal ltac:(rewrite Run;exact Time)Source))as Duties.
refine(YiUv input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Time Memory Nest Buf Reserved0 Move(Yi2D input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) (Yi2M start lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))Duties))_).
intros p r I base len Rel watch Cell.
refine(Yi06 s lower ev rec msg watch(Yi04 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)D Site ActWarm(proj1 Source)Reserved0 Clear p r I base len Rel watch Cell)_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(Y86 base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(YdY s bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcN x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfP bs tx msg fence first x s ev Eq Target)as Ta.
destruct(Yi2J input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi2n input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site)Journal Source
h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcX1.
Module QcX2.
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
Import QkL QcI Qn7 QfM QEP QY QaD QmQ Qid Qfm QhH QaR QN Qaq Qas Qaz Qa3 QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiXu {F}(s t:state 64 F)bs tx msg:=forall ws item,YaC s ws item ->Ycf s ws bs ->Yto bs tx msg item ->YaC t ws item/\Ycf t ws bs.
Definition YiXv {F}(s:state 64 F)bs tx log msg fence first a:=
(exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\w2n(YE bs)+64<=w2n b/\
YV log YJ b len/\YB b len a).
Definition YiXw {F}(s:state 64 F)bs tx log msg fence first a:=
(exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
w2n ws<=w2n a/\w2n a+8<=w2n bs) \/YiXv s bs tx log msg fence first a.
 
Theorem watched_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:YfG bs pl rows n bo arr tx log buf msg fence first s frames ->YeT s t bs tx msg fence first ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YiXw s bs tx log msg fence first a ->memory t a=memory s a) ->YiXu s t bs tx msg.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&_)Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more&Rt&Sub).
destruct Rt as(stop&_&_&_&Pt&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
specialize(Loc _ _ Cache).
pose proof(Yla s _ bs _ Cache Place)as(_&Span).
destruct Cache as(hp&H&A&Max&Low&R).
pose proof R as(Bind& (_&Slot) &_&Room&Ready).
split.
- assert(Frame:YbX t hp ws item).
{ refine(Yiz s t hp hp ws item R(N.le_refl _)G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold YB in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+pose proof(YtY _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold YB in Cell;lia].
+right;eexists;exists b,len;exact(conj Tables(conj(or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B&WordAt&Size&Old&Base&Width&Wide&Min&Ak&An&Ao&End&Shape).
do 11(split;[assumption|]);split;[|exact Shape].
assert(Last:more(array_order(table_arrays_at item)) ((YcX(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrr s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End QcX2.
Module QcX3.
Import Qfa.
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
Import QbMY QDN QbNW QY Qko QGZ QAS QGc Qr8 QaJ Qap Qwo QCC QaD QQ Qab Qce QJ Qah Qx1 QN QG Qcu QaQ Qea QkL QcUy Qid Qfm QcI QhH QeN Qkk Qar Qes QbO Qb0 Qgq QcJd Qaz Qaq QcX2 QZe Qag Qij Qn9 Q7i.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YiXx input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->Yax s ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\
(forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=fun y:state 64 HostMemory.HostMemory=>forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory s a).
assert(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y _ Mem Old ws Bind a L U;rewrite Mem;[exact(Old ws Bind a L U)|].
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ exact(conj(proj1 Result)(proj1(proj2 Result))). }
refine(Y8e Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfzu start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M Hit Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&_&Same&St).
split;[exact Ry|split;[|exact St]].
intros ws Bind a L U;rewrite Same;[now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s)|].
pose proof(proj2(Yhy0 input ctxt s0 k s ws kb D Site Bind Key)).
pose proof(proj1 Order).
split;[right;lia|split;[left;lia|split;[lia|]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YiXy input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->w2n log+YJ<=w2n tx ->Yax s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ t p b len ->YcJ s p b len) ->
(forall a,YiXv s bs tx log msg fence first a ->memory t a=memory s a) ->YfG bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yrj s t.
Proof.
intros D start M Site After Links Fetch Run Move Nest X Reserved0 Old Back High.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec(proj1 X))as Low.
refine(YiTU s t bs pl rows n bo arr tx log buf msg fence first _ _
Old _ Move _ _).
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(watched_cache s t bs pl rows n bo arr tx log buf msg fence first _ Old Move _ Dom Byte _).
+exact(Yar _ _(proj1 ws_pointer_after_init) (YA,s)
(proj1(path_mapped _ _ _ _ M Site))eq_refl _ _ Run).
+intros a[(ws&Bind&L&U)|Above];[|exact(High a Above)].
destruct Old as(_&_&_&address&lo&prior&_&R&Fl&_).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(items&Prev&_).
exact(proj2(YiXx input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links Prev Fetch Run)ws Bind a L U).
- intros address lo items R.
exact(proj1(YiXx input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links R Fetch Run)).
- intros _ p r I b len Part;split;[exact Reserved0|exists p,r;exact(conj I(Back p r I b len Part))].
Qed.
End QcX3.
Module QuO.
Import Qo6 Qdo QQZ.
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
Import Qij Q0x QDc QOZ Qxl Q2F QbMY QDN Qar QT Qag QU QRo Qe5 Qf5 Qcc Qr8 QaJ QbD Qap QaF QaD QaU QQ Qbk Qab QaE Qce Qao QJ QaV Qac QoF Qil QN Qas QGf QbEw SiteTracker Qat Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Local Abbreviation Step:=(@Yz3 F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Same:=(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After).
Definition YiXz(x:state 64 F):=Step x/\account_snapshot s x bs tx.
Lemma YiY0(x y:state 64 F):Yl y=Yl x ->YiXz x ->YiXz y.
Proof.
intros E(Sx&Snap);exact(conj(Same x y E Sx)(YdX s x y bs tx E Snap)).
Qed.
Lemma YiY1(x y:state 64 F):memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->YiXz x ->account_snapshot s y bs tx.
Proof.
intros D B Keep(((prior& (rn&_&_&_&_&RM&_) &_) &_) &Snap).
refine(Ych s x y bs tx Snap(Y1B x y bs pl rows n bo arr tx log builder msg fence first _ RM(fun _ _ W=>W)D B _)).
intros a _ End _ _;exact(Keep a End).
Qed.
Definition YiY2 main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.
Theorem tracked_return main(start t:state 64 F)lower ev rec:mapped start ->Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Step s ->YiY2 main start lower ->evaluate(YA,s)=(None,t) ->YiXz t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yaf r ->YiXz y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRZ h y ev YiXz r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Data Inv;split.
+exact(YiUF bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z Data(proj1 Inv)).
+destruct Data as(_&D&B&W);exact(YiY1 x z D B W Inv).
- intros site f args x p ls rt v z Name At Here(Px&Snap)Call0 Eval Time0.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px Call0 Eval Time0)as(Post&Next).
exact(conj Post(Ych s x z bs tx Snap Next)).
- exact(YiY0 s h Eq(conj Seed(Yjd s bs tx))). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfb7)by(right;now left).
set(Q:=fun y:state 64 F=>YiXz y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=YaZ s(n2w op)).
pose proof(YiN main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(YiY0 x y SF W)|].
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
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(YiY0 z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(YiY0 last t Fin).
pose proof(YiY0 z entry eq_refl Qz)as Entry.
split;[|exact(YiY1 entry last Dom Be(fun a End=>Words a ltac:(lia))Entry)].
destruct Entry as((Rows&Place&Cache) &_).
split.
+apply(Yfx9 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last YmF _ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _(YmF,entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros;apply Words;lia.
+split.
{ refine(Yhe entry last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia. }
refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
*intros key I;apply Keys;apply in_or_app;now left.
*exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros;apply Words;lia.
Qed.
End Layout.
End QuO.
Module QcX4.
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
Import QkL QcI Qbkd Q2F Qfo Qar Qes QBg Qr8 Qn9 QbV Qqv QbO QcVM Q8q QpG QlX QHx Qid QyH QhD Qm3 Qaq Qas Qae Q7i.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiY3(s t:S)ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb:let frames:=(ev,rec)::tail in let builder:=BuilderKeyBuffer buf in
YaM s ev rec tail ->nested_frames root stack frames ->xinv ev rec tail l s ->Yo s hp ->Ysk s msg ->Yr3 s bs tx msg fence first ->Yui s ->YeT s t bs tx msg fence first ->Ygv0 s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s frames) ->
(forall item address inner,Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall q,List.In q inner ->Yaw(fun b len=>Yn0 s frames b len \/YnZ ws item b len)q) ->
(forall b len,Yn0 s frames b len ->forall c k,YZ item c k ->YV b len c k) ->Yop t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner) ->YfG bs pl rows n bo arr tx log buf msg fence first t frames/\Yrj s t.
Proof.
intros frames builder C N X Ptr Floor Owner Order Move Headers Post(_&item&address&inner&Pl&Gaps&Loc&High&Rows&Sep)Step.
destruct(Step item address inner Pl Rows Sep High)as(Pt&Next).
split.
2:{ refine(YiTS s t ws item item(proj1(proj2 Pl)) (proj1(proj2 Pt))_).
intros base Top b len _ _ _ Clear;exact Clear. }
destruct(YiUk s t ev rec tail l root stack bs tx msg fence first hp C N X Ptr Floor Owner Order Move Headers Post)as(_& (owns&R&All) &_).
pose proof X as(_& (_&Tl&_) &_).
destruct Post as(Xt&_&Obs).
pose proof(proj1(proj1 Xt))as St.
pose proof(YiLk s t ev rec tail root stack C N St Obs)as Ct.
destruct Headers as(Del&Log).
assert(Back:forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
assert(Old:YMY s(fun b len=>Yn0 s frames b len \/w2n hp<=w2n b)).
{ intros e r rest Ch p v I b len Item;left;exact(YiLj s ev rec tail C e r rest Ch p v I b len Item). }
assert(Carry:YMY t(fun b len=>Yn0 s frames b len \/w2n hp<=w2n b)).
{ refine(Yi1g s t ev rec tail root stack _ C N Tl Old St Obs _).
intros b len P;destruct(Back b len P)as[A|Fresh];[left;exists ev,rec;split;[left;reflexivity|exact A]|now right]. }
refine(YiLm t bs pl rows n bo arr tx log buf msg fence first frames ws kb(Yn0 t frames)_ _).
2:{ intros p r I b len P;exists p,r;auto. }
split.
{ refine(Yej t bs tx msg fence first _ owns R _).
intros b len(p&r&I&P);exact(All ev rec tail Ct p r I b len P). }
exists item,address,inner;refine(conj Pt(conj Gaps(conj Loc(conj _(conj Next _))))).
- intros b len(p&r&I&P)c k Seg.
destruct(Carry ev rec tail Ct p r I b len P)as[A|Fresh];[exact(High b len A c k Seg)|right].
pose proof(proj1(proj2 Pl))as(h&H&_&_&Min&Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(proj2(proj2(Yk3 s hp ws item Min Ready c k(or_intror Seg))))Fresh).
- intros q I b len c k[ (p&r&Hit&P)|Watch]Seg;[|exact(Sep q I b len c k(or_intror Watch)Seg)].
destruct(Carry ev rec tail Ct p r Hit b len P)as[A|Fresh];[exact(Sep q I b len c k(or_introl A)Seg)|right].
destruct Rows as(_& (_&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext I h old fresh warm Lay))as Rq.
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(YP4 s hp q c k Rq Seg)Fresh).
Qed.
End QcX4.
Module QcX5.
Import QcTk Qdo QZ QY.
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
Import QcI QbkV QbSD Qxl QHf QEP Qar Qn9 QaD QkZ Qd6 Qo6 QeN QaI Qm3 QaR QN Qaq Qas Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Lemma YiY4 {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Ygq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a) ->account_snapshot x t bs tx.
Proof.
intros(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Gr&_)Dom Byte Keep.
refine(YiPl x t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply Keep;left;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Gr row InGroup))|].
intros b len a Part Cell;apply Keep;left;right;right;right;exists row,b,len;auto.
Qed.
 
Theorem YiY5 {F}(s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n log+YJ<=w2n tx ->
(forall q,List.In q L ->Yaw(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcJ s ev base len/\w2n msg+176<=w2n base/\
exists owns,Y7 x bs tx msg fence first owns/\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->Step t/\account_snapshot x t bs tx.
Proof.
intros builder Step After SepRows SepCache(Rows&Placed&Cache)Ptr Pt Al Span Dom Byte Keys Owned Frame.
destruct(Yla x ws bs item(proj1 Cache)Placed)as(Base&Woff).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ytc x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YB in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YB in J;lia].
destruct(YfIc x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y1l x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y1l x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y1l x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split;[|exact(YiY4 x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygus x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold Y7V,Yh8;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YP4 x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YB in Cell;lia|].
intros d size Hit.
pose proof(SepRows r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YV in Clear;unfold YB in Cell;lia.
- split.
{ apply(Yhe x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a _ Low;apply Frame;[lia|];intros b k U;destruct(Owned b k U)as(_&Above&_);lia. }
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yo in Hp,H0;rewrite Hp in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yiz x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*apply Keys;cbn;tauto.
*intros base len a R W.
destruct(Yk3 x hp ws item Low C0 base len R)as(_&_&End).
unfold YB in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc&Above&_).
destruct R as[(-> & ->)|Seg].
-- lia.
-- pose proof(SepCache d size Alloc base len Seg)as Away;unfold YV in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqZ x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcX5.
Module QcX6.
Import Qdo.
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
Theorem YiY6 {F}(s h x t:state 64 F)pl rows n bo arr log buf address lo kb ws item L ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=@Yz3 F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall q,List.In q L ->Yaw(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->Yb8 s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Q t/\account_snapshot x t bs tx.
Proof.
intros Q Before After SepRows SepCache Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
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
destruct(YGG(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(FromY:Q t/\account_snapshot y t bs tx).
2:{ exact(conj(proj1 FromY)(Ych x y t bs tx(YdX x x y bs tx eq_refl(Yjd x bs tx))(proj2 FromY))). }
refine(YiY5 s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(Yev s ev)cursor top
After SepRows SepCache(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+exact(YbI _ _(Ybx(strlit "journal_n")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "journal")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "journal_cap")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "ws")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya4 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygtx s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QcX6.
Module QcX7.
Import QcV9 Qdo QQZ QaA.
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
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YiY7 input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\Qdo.account_snapshot en z bs tx.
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
destruct(YiU8 input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_introl(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgJl input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiTm input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ych en x _ bs tx(YdX en en x bs tx eq_refl(Yjd en bs tx))_).
refine(Ych x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(YdX y last st bs tx eq_refl _)end.
refine(Y1B y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YiUF bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem YiY8 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\Qdo.account_snapshot x z bs tx.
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
destruct(YiY7 input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w ws item items
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Run)as(Z&Snap).
exact(conj Z(Ych x y z bs tx(YdX x x y bs tx eq_refl(Yjd x bs tx))Snap)).
Qed.
End QcX7.
Module QcX8.
Import Qdo QVL.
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
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YiY9 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\Qdo.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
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
destruct(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rows&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mode:account_key_phase true y tx key/\ YeW y bs key \/Ye6 y tx 8 20 key/\Ye6 y bs 72 20 key).
{ destruct Key as[Sep|New].
- assert(Mode:Yd6 y bs tx key).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
left;exact(Yf5 y bs tx key(proj2(proj2 I))Mode).
- right;exact(Ylf y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
destruct(YiTo input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v ws item kb
D M0 Sys Path U P(conj Cache Rows)Before After Sponge Work Mode A Run Bound)as(Next&Live).
split;[exact(conj Live Next)|].
refine(Ych x y z bs tx(YdX x x y bs tx eq_refl(Yjd x bs tx))_).
refine(YiTy input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge I key _ A).
destruct Key as[Sep|NewKey];[now left|right].
exact(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)NewKey).
Qed.
End QcX8.
Module QcX9.
Import Qdo QcVt.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(items:list table_instance).
Local Abbreviation Step:=(@Yz3 F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YiYA(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\Qdo.account_snapshot x z bs tx.
Proof.
intros M B At Here En Run Old.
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
destruct(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rs&Cs).
split.
2:{ exact(Ych x y z bs tx(YdX x x y bs tx eq_refl(Yjd x bs tx))
(YiWB y z ev bs pl rows n bo arr tx log builder msg fence first a _ v
Fr RM Mx Act S168 S152 Key Run)). }
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(YgML y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End QcX9.
Module QMk.
Import QuO Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qee Qar QT Qan QaJ QaD QQ Qa6 Qab Qai Qao QJ Qb8 Qac QcX7 Qo6 QcX8 QcX9 QN Qas SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Section Cases.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb ws:word 64)
(item:table_instance)(items:list table_instance).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Definition YiYB lower f:Prop:=forall h site args x body ls rt v z,reached YA s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.
Theorem YiYC input ctxt s0 k root stack ev rec tail l a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped s ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->YiYB lower(strlit "move_ether") ->YiYB lower(strlit "emit_transfer_log") ->YiYB lower(strlit "htab_set") ->YiY2 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items YA s lower.
Proof.
intros D start Sys U P Floor Before After Cache M B Loc Order Move Emit Del.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YiYA s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YiY8 input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old).
- exact(YiY9 input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Move h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Del h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Cases.
End QMk.
Module QcXA.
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
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YiYD input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->
(forall q,List.In q items ->Yaw(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiYB s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "htab_set").
Proof.
intros D boot main builder Log SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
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
exact(YiY6 s h x z pl rows n bo arr log buf address lo kb ws item items ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcXA.
Module QcXB.
Import QcX5 Qdo.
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
Import HostMemory.
Import Qij QcI QbXS QbWX QbkU QbkV QbkS QbWZ QbSD Qxl QHf Qbgy QEP Qar QY QT Qag Qa2 Qn9 Qap QfQ QaF QaD Qd6 QQ Qab QJ Qo6 Qm3 QN Qaq Qas QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Theorem YiYE input ctxt s0 k(s:state 64 HostMemory.HostMemory)x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->w2n log+YJ<=w2n tx ->YjO s bs tx msg fence first ev ->
(forall q,List.In q L ->Yaw((YcJ s ev))q) ->
(forall b len,(YcJ s ev)b len ->forall c k,YZ item c k ->YV b len c k) ->YZ7 s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot x t bs tx.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Res SepRows SepCache Pres(Rows&Placed&Cache)Run.
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgOd x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygur input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res(Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
destruct(Yla x ws bs item Cx Placed)as(Base&Off).
assert(Older:forall a,w2n a+8<=w2n hp ->
(forall data cap,Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->(YcJ s ev)data(8*cap) ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->memory t a=memory x a).
{ intros a Low Away.
refine(YZl input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim Low _ Run).
refine(Yguo s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size Small Heap.
apply(Away data cap Data Size Small Heap);right;exists l,cap;auto 8. }
assert(Band:forall a,w2n a+8<=w2n bs ->memory t a=memory x a).
{ intros a Low;pose proof Lay as(_&_&_&_&_&_&MF&FH&_).
apply Older;[lia|];intros data cap Data Size Small Heap _.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia. }
split;[|exact(YiY4 x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygus x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;destruct I as[<-|[<-|[<-|[]]]].
*exact(YbI _ _(Ybx(strlit "journal_n")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbI _ _(Ybx(strlit "journal")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbI _ _(Ybx(strlit "journal_cap")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold Y7V,Yh8;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YP4 x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
unfold YB in Cell;apply Older;[lia|].
intros data cap _ _ _ _ Chain.
pose proof(SepRows r I data(8*cap)b len Chain Seg)as Away;unfold YV in Away;lia.
- split;[apply(Yhe x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;auto|].
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yiz x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
*intros base len a R W.
pose proof(Yk3 x hp ws item Low C0 base len R)as(_&_&End).
unfold YB in W;destruct R as[(-> & ->)|Seg];[apply Band;lia|].
apply Older;[lia|];intros data cap _ _ _ _ Chain.
pose proof(SepCache data(8*cap)Chain base len Seg)as Away;unfold YV in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqZ x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcXB.
Module QcXC.
Import Qdo.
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
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YiYF input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->
(forall q,List.In q items ->Yaw(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiYB s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "emit_transfer_log").
Proof.
intros D boot main builder Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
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
assert(FromY:(@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items)z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ych x y z bs tx(YdX x x y bs tx eq_refl(Yjd x bs tx))(proj2 FromY))). }
refine(YiYE input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Res SepRows SepCache _(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QcXC.
Module Q5V.
Import Qab QcVq Qdo QcV4 Ql7 Qaq QaQ Qas Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbNC Qjp QOZ QbN0 QY QT QbLh Qb09 QU Qax QdI Qr8 Qair QaD QQ Qa6 Qdu Qfb QdT Qaf Qao QacO QJ QbLf Qah QN QdC Qaz QbLm Qbv Qam QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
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
Lemma Y6x {F}(s t:state 64 F)bs tx:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->account_snapshot s t bs tx.
Proof.
intros Mem Dom Byte;split.
- intros spec I z h br R Name Keep;split.
+unfold Yj;rewrite Mem;exact Name.
+intros b len a Part Cell;rewrite Mem;exact(Keep b len a Part Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(YlA t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym Dom) (eq_sym Byte)_).
intros;now rewrite Mem.
+unfold Yj in Slot;now rewrite Mem in Slot.
Qed.
Theorem YiYG {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->reached clear_storage en YIr caller ->account_snapshot en caller bs tx.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After At.
set(P:=fun s=>account_snapshot en s bs tx).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Snap.
exact(Ych en s t bs tx Snap(Y6x s t bs tx(f_equal fst Data)Dom Byte)). }
assert(Seed:P en)by exact(Yjd en bs tx).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YIr=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YIr caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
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
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(Ych en z t bs tx(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YiTs z t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 24 52 56 32)tab ret(proj1 Tz)ltac:(right;right;now left)Field(path_mapped _ _ _ _ Map Entered)T _).
left;exists key,(n2w 1);exact(conj K(conj V Run)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(YTK en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
refine(Ych en s t bs tx Live _).
exact(YiW5 s t bs pl rows n bo arr tx log builder msg fence first(proj1 Order)ltac:(lia)Names Domain Byte Words(proj1 Init)).
Qed.
End Q5V.
Module QcXD.
Import Q5V QcVp Qb2y QaR QaW Qad.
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
Import QaA Qbac Qar QY QT QU Qr8 QZ QaD QQ Qab QJ QcTk QcV4 Qdo QbL4 Qi5 Qbh QaI QN Qaq QG Qaz QaQ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiYH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first rowfloor kbuf address lo L tab key ret:mapped s ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address builder msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M(prior& (rn&N&_&D&_&R&_) &_)Before After Slot T K Run.
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yfse(Yi guestFn_jdel)s s t hp log tab key rn ret M H Lim Fit J Cap T K N(reached_root _ _)Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y6x s t bs tx(f_equal fst Same)Dom Byte). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YVB s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 32=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdX en fin t bs tx Ft _).
refine(YiTs en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 32 20 24 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
now right.
Qed.
End QcXD.
Module QcXE.
Import Q5V QcXD Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbNC Qjp QbkG QbkH QbkI QbkJ QbkK QOZ Qee QbNG Qar QY QT QSL QbLh QU Qbj5 Qr8 QaD QQ Qa6 Qab QJ Qac Qah Qaa QN QdC QG Qaz QbLm Qbv QaQ QD4 Qm5 QmR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
 
Theorem YiYI start u t ret L ws item kb:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->account_snapshot u t bs tx.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yy b=Yy a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(Yyr a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfyZ a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yfur u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Y6x u t bs tx(f_equal fst Early)Domain Byte).
- assert(Pre:P caller).
{ refine(Ygub u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(Ygua x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof(YiYG u caller bs pl rows n bo arr tx log builder msg fence first
Map Init Order Key KeyGap After At)as Scan.
refine(YdX u last t bs tx Exit _).
refine(Ych u z last bs tx(YdX u caller z bs tx Entry Scan)_).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YTK u caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yel caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YXD u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
exact(YiYH z last bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L tab addr value(path_mapped _ _ _ _ M Path)Rz Before After Slot T K Eval).
Qed.
End Loss.
End QcXE.
Module QcXF.
Import QcVp Qb2y QaR QaW Qad.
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
Import QaA Qbac Qar QY QT QU Qr8 QZ QaD QQ Qab QJ QcTk QcV4 Qdo QbL4 Qi5 Qbh QaI QN Qaq QG Qaz QaQ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiYJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDE(Yi guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YVB s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 16=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdX en fin t bs tx Ft _).
refine(YiTs en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 16 20 24 32)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.
End QcXF.
Module QcXG.
Import QFQ Q5V QcXF Qdo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe Q0x Qjp QbYg Qhe QJj Qbec Qee QDN QbNG QKp QY QT QFt QbLi QU Qr8 QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas QG Qaz Qbv QaQ Qae Qea QlH QaW QCI QD4 Qm5 QmR QbkF.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYK(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Rows en ->Cache en ->
(forall u v value,reached commit en clear_storage u ->R u ->YbZ u bs tx ->Yb1 u tx ->
(forall spec,List.In spec tx_rows ->Yf1 u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->account_snapshot u v bs tx/\Rows v/\Cache v) ->mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->(YcL bs ca \/YiO en bs tx msg fence first ca) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->account_snapshot en t bs tx/\Rows t/\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>account_snapshot en st bs tx/\R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
(YcL bs ca \/YiO st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
{ exact(Ych en u v bs tx Snap(Y6x u v bs tx(f_equal fst Data)Dom Byte)). }
split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Yqv u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuW u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YguG start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK en u tx Code Visit Ts)as(tab&k&val&_&Slot&T&Arg&V).
exact(Ych en u v bs tx Snap(YiYJ u v bs pl rows n bo arr tx log builder msg fence first tab k val value(path_mapped _ _ _ _ Map Visit)Tables Before After J C Slot T Arg V Eval)). }
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx8 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YguS en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Yqv u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)as(Step&Layout).
split;[exact(Ych en u v bs tx Snap Step)|].
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(Yqv u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgUZ u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y0o en t ret P Code Same Writers Run(conj(Yjd en bs tx)(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0))))))))as(Sn&_&_&_&_&_&Result).
exact(conj Sn Result).
Qed.
End QcXG.
Module QcXH.
Import QbkL QcXE QcXG Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbNC Qjp QbkG QbkH QbkI QbkJ QbkK QOZ Qee QbNG Qar QY QT QSL QbLh QU Qbj5 Qr8 QaD QQ Qa6 Qab QJ Qac Qah Qaa QN QdC QG Qaz QbLm Qbv QaQ QD4 Qm5 QmR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Theorem YiYL start u t ret ca L ws item kb:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->(YcL bs ca \/YiO u bs tx msg fence first ca) ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->account_snapshot u t bs tx/\Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YiYK start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
split.
- exact(YiYI bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
- exact(Yguc bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.
End Loss.
End QcXH.
Module QcXI.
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
Import QT Qag QaT Qa7 QlU QOM Qts Qbi QdD Qcz Qaf QJ Qaa Qjg QN QG Qii.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Theorem YiYM input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_move_ether)sys ->reached(Yi guestFn_move_ether)sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Safe).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe move_initialized Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Visit)Stable Route)).
exact(Y3n input ctxt s0 k st D Visit).
Qed.
End QcXI.
Module QN7.
Import QVL QcXH Q5V QQZ Qdo QaI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjh QbkL QbkM QD4 Qbf3 QSa Qxl QbYf QCu Qb6 Q0f Q7J QbkO QKp QEP Qar QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QgB QQ QbS Qa6 Qfb Qs4 Qn5 Qab Qai QdT Qaf QJ Qb8 Qo6 QWO QcXI QnS Qaa QN QdC QG QmR QcI2 Qaz Qbv Qae Qam QCI QbLq Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Theorem YiYN input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Yba start ws ->YtZ log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiO en bs tx msg fence first sender) ->
(YcL bs recipient \/YiO en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Step fin/\account_snapshot en fin bs tx.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Yb8 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
refine(proj1(_:P fin)).
apply(Yguj en fin P value M(conj(conj Initial(Yjd en bs tx))(conj Live(fun X V=>V))));[| | | | |exact Whole].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(Y6x x y bs tx(f_equal fst Same)Domain Byte))].
apply(YiUF bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(YuW x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(YiTe x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yo in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxy x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/YiO z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yqv en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yqv en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb8 z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YgUY input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhtQ input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\YeW z bs key \/Ye6 z tx 8 20 key/\Ye6 z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yd6 z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q7J.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Yf5 z bs tx key Ix Look).
- right;exact(YguE z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(YdX en x z bs tx eq_refl Snap)
(Y7x input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiTn input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb
D(fun p u=>YiYM input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym9 en u move(Yi guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/YiO u bs tx msg fence first key)).
{ destruct(YNd en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yqv en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yqv en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:YoB tx key \/YiO u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgzS u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yla u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiYL bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhe u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))).
Qed.
Theorem YiYO input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Yba start ws ->YtZ log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiO en bs tx msg fence first sender) ->
(YcL bs recipient \/YiO en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Step fin.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
exact(proj1(YiYN input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient D Root Work Gap High Initial Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap)).
Qed.
End QN7.
Module QcXJ.
Import Qdo.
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
Import QEy Qjt QD4 QCd QOM QOi Qee Qb6 QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qts QJ Qb8 Qah Qo6 QMk QN7 Qaa QN QdC SiteTracker QG Qaz Qbv.
Import QJj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YiYP input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->Yba start ws ->YtZ log items item ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Step t/\account_snapshot en t bs tx.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old.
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
exact(YiYN input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YLg _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem YiYQ input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
Yba boot ws ->YtZ log items item ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiYB s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "move_ether").
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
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
assert(FromY:Step z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ych x y z bs tx(YdX x x y bs tx eq_refl(Yjd x bs tx))(proj2 FromY))). }
exact(YiYP input ctxt initial k s ws item items address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QcXJ.
Module QvI.
Import QuO Qdo.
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
Import Qjt QcI QD4 Qee QHf Qar Qb5 Qes Qn9 QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qb8 QcXA QcXC Qo6 QcXJ QMk QeN QN Qaq QdC Qas QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYR input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Yba start ws ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall q,List.In q inner ->Yaw(fun b len=>YcJ s ev b len \/YnZ ws item b len)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->YiY2 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner YA s lower.
Proof.
intros builder D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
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
assert(Gap:YtZ log inner item).
{ intros b0 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YV in*;tauto. }
assert(SepRows:forall q,List.In q inner ->Yaw(YcJ s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YiYC s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner
input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YiYQ input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiYF input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiYD input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.
Theorem YiYS input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner:let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Yba start ws ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall q,List.In q inner ->Yaw(fun b len=>YcJ s ev b len \/YnZ ws item b len)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->YiY2 s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner YA s lower.
Proof.
exact(YiYR input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)).
Qed.
End QvI.
Module QcXK.
Import QuO Qdo.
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
Import QkL QcI Q2F Qee QHf Qar Qb5 Qko Qfa Qes Qr8 QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qo6 QcVO QcX4 QpG QlX QHx Qid QyH QhD QeN QN Qaq Qas QG Qae QvI Qqv Qjp Qn9 Q7i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYT input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Yui s ->Ysk s msg ->Yr3 s bs tx msg fence first ->YeT s t bs tx msg fence first ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->rj_inv s ev rec tail l bs tx msg fence first t/\
YfG bs pl rows n bo arr tx log buf msg fence first t frames/\Yrj s t.
Proof.
intros D start builder frames U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order Stack Owner Move Head.
destruct(YiUp input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order)as(H&R).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)as(_&ws&old&_&Work&_&_&_&Cache&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
split;[exact R|].
refine(YiY3 s t ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb
Chain Nest X Ptr Stack Owner Order Move H R _ _).
- refine(YJa s bs pl rows n bo arr tx log buf msg fence first frames ws old kb Head _ C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I b len Item;exact(conj(Full ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros item address inner Place Rows Sep High.
assert(Writers:YiY2 s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner YA s lower).
{ refine(YiYS input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Work _ _ _).
- exact(proj1(proj2 Head)ws item(proj1(proj2 Place))).
- intros q I d size b len[A|A]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact A]|exact Seg].
+exact(Sep q I d size b len(or_intror A)Seg).
- intros b len A;apply(High b len);exists ev,rec;split;[now left|exact A]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After
YA s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcE s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Rows Place)Writers Run)as((Nxt&Post) &_).
exact(conj Post Nxt).
Qed.
End QcXK.
Module QcXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbVu QbV QaF QjX Qta QbO Qs5 QjN QwS Qac QcRu QpG Qie Qid QyH QhD QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
 
Theorem YiYU(start s t y:S)lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb:Yl y=Yl t ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->Yui s ->
(qbb s ev rec t \/YUX start s s t ev rec tail lower) ->
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YF t ev ->~YHF t) ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s((ev,rec)::tail)) ->YhW bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros End Chain Nest Pack Order Route Cells Fresh Bundle.
pose proof(proj2(YiLQ start s t lower ev rec tail root stack _
Chain Nest Pack Order(YiLj s ev rec tail Chain)Route Cells Fresh))as Back.
intros e r rest(E&R&Ch).
assert(Ct:YaM t e r rest).
{ rewrite(f_equal(@globals 64 _)End:globals y=globals t)in E,R.
exact(conj E(conj R(Yie y t e r _(eq_sym(f_equal(@memory 64 _)End))Ch))). }
apply(Yh5 bs pl rows n bo arr tx log buf msg fence first t y _ End).
exact(YiLm t bs pl rows n bo arr tx log buf msg fence first _ ws kb _ Bundle(Back e r rest Ct)).
Qed.
End QcXL.
Module QcXM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ QfL Qb6 Qdb Qar Qko Qes QaJ QcW FrameIterationWork Qba QbZ Qak QbV QbK Qaj QjX Qta Qbx Qa1 QQ QbO Qje Qab QjN QaE Qcr QJ Qac Qfm QcR1 QcR0 QcRt QcXL Q0Y QpG QlX QcRf QcRe QcRs Qie Qid QyH QhD QeN QN QG Qat Qau.
Import Qla Q7i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YiYV(a u:S)bs pl rows n bo arr tx log buf msg fence first:=exists ws kb X,Yjc a bs pl rows n bo arr tx log buf msg fence first ws kb X/\
forall tag,Ydu tag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydu tag u bs pl rows n bo arr tx log buf msg fence first ws kb X.
Theorem YiYW input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live Aux:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiLO start head lower ->YiLM start head lower bs tx msg fence first Live ->YiL5 start head lower bs tx msg fence first Live Aux ->YiL3 start head lower bs tx msg fence first Live Aux ->forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Live x ->Aux x ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->
~YbP(dec_clock x)y j ->y=YjN(dec_clock x)u pc ->
~YeK a op ->List.In(w2n op)Yfr ->List.In(w2n op)Yn2 ->Y8 a ->w2n bs<=w2n log ->
(forall root stack ev rec tail l ws kb,YaM x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->
(qbb a ev rec u \/YUX start a a u ev rec tail lower) ->YZK a u ev rec tail ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->forall stamp,Ydu stamp a bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 a((ev,rec)::tail)) ->Ydu stamp u bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 a((ev,rec)::tail))) ->YhW bs pl rows n bo arr tx log buf msg fence first y/\Yrj x y/\
YiYV a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Launch Quiet Paid Create x y j Past On Run Next Time Lx Evidence Bank W(Full&Floor&Own&Order&Store)pc u op a Pc Site Fetch Call NC EndFull No I Byte Arena Before Action.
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
assert(Handlers:Y7O(w2n op)YA a a ev rec tail).
{
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
Arena ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[Yn2 List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiJu(w2n op)YA a a u ev rec tail l bs tx msg fence first
Ca Xa(YA0 x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
Arena ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiJs start a u ev rec tail lower(YQ _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
destruct(Yjv input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(Ymz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)as(_&ws&old&_&_&_&_&_&Cache&_).
assert(End:Yl y=Yl u)by(rewrite EndFull;reflexivity).
enough(Init:Yjc a bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 a((ev,rec)::tail))).
{ destruct(YiTV bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 a((ev,rec)::tail))a u Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key))as(Post&Motion).
refine(conj _(conj(YiTT x a u y eq_refl End Motion)_)).
2:{ exists ws,kb,(Yn0 a((ev,rec)::tail)).
exact(conj Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key)). }
exact(YiYU start a u y lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb
End Ca Nest(proj1(proj2 Xa)) (YEB x a eq_refl Order)Route Cells Fresh Post). }
refine(YJa a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain Before Cache).
destruct(YA0 x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(Yyt x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
Qed.
End QcXM.
Module QcXN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbw5 Q7E QbfQ Qcf Qx7 QT Qes QaJ Qbp Qf1 Qbn QaN QbS QbO Qbk QcO6 Qai QJ Qac Qah QcR3 QcR2 Qzh Qkk Qaa QN Qaq QG Qks Qau.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Lemma YiYX input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->
(forall e pre,reached YA a(Yi(YaA op))e ->Yl e=Yl a ->evaluate(before_mark Yb0(Yi(YaA op)),e)=(None,pre) ->Yiw pre ev) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->QcO6.paid_ready h(YaA op)) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->forall pre rr,evaluate(before_mark Yb0(Yi(YaA op)),h)=(rr,pre) ->YaX rr ->YN3 a pre ev) ->
(forall h y r,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate((Yi(YaA op)),h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yev a p b len ->forall x,YB b len x ->memory y x=memory a x) ->YiJv op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room Ready Prefix Heap h y r At Eq Eval Flow.
assert(Kind:YaA op=guestFn_op_callcode \/YaA op=guestFn_op_call)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Eval)as Le.
assert(Rows:forall target v en,caller_path Yb0 target v(Yi(YaA op))h ->reached(Yi(YaA op))h Ybo en ->Yy en=Yy v ->YEx v en ->YAb en).
{ intros target v en Path Hit Same Addr.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
exact(Y3j _ _ h pre v en Exec Hit Data(eq_trans Same(eq_sym Data))Addr(Ready h At Eq pre v target Exec Path Data)). }
destruct(YhHM input ctxt s0 k lower a h y(YaA op)r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(Yn _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) (proj1(or_comm _ _)Kind)Nest X Hp Hi(fun pre rr E L=>YiJx a pre ev(Prefix h At Eq pre rr E L))Rows(fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QcXN.
Module QcXO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo Qee Qbvu QPD Qx7 Qb5 QT Qkh Qb0 QaJ Qap QaF Qf1 QbK QUH QEe Qrs QpP QQ Qab Q0I QcO3 QcME QcO5 QcMG Q7W QcO4 QZd Qai QJ Qac Qah Qzh Qaa QaI QN QG Qd3 QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiYY input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->evaluate(YeC op,e)=(None,pre) ->Yiw pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec.
assert(Data:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Fe).
pose proof(Yep a e ev rec Data Ex)as Se.
pose proof(Yem a e ev Data Pb)as Be.
assert(Ae:Y8 e)by(unfold Y8,YaK in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:rjbL e ev rec e)by exact(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)).
pose proof(evaluate_decls_functions _ guestAst s0 D)as Cs.
pose proof(Yn _ _ _ _ _ _ Site Rl)as Root.
assert(Kind:exists bnd,(YaA op=guestFn_op_call/\bnd=YNy) \/ (YaA op=guestFn_op_callcode/\bnd=cc_bnd)).
{ destruct Op as[->| ->];[exists YNy;left|exists cc_bnd;right];split;reflexivity. }
destruct Kind as(bnd&Kind).
refine(proj2(YiCE e pre ev rec _ bnd Kind Me Fr Gap _ Ie Exec)).
intros site f args B Wm Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Run Fl.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YFA start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap Ix Enter Run Fl)|].
exact(YhH6 start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Run Fl Fits). }
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCB input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCD input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YKy op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|Al]].
- exact(YiC8 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst f;destruct Op as[->| ->].
+exact(YiC7 input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
+destruct Kind as[(Bad&_)|(_& ->)];[discriminate Bad|discriminate B].
Qed.
End QcXO.
Module QcXP.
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
Import Qjh Qbe Qc1M Qc1T Qc1G QKS QNO QT QU Qan Qaj QgB QQ Qab Qai QJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYZ sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Yk6 en z bs tx msg fence first sel.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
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
assert(At:reached QG.entry_call start(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof(proj2(YhQN sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y3N en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(Yim en y last _ _ _ _ _ sel(Yim en x y _ _ _ _ _ sel(Yon en x _ _ _ _ _ sel eq_refl)Keep) (YhQ7 y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QcXP.
Module Q9F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qxo Qc1K QbNh QKS Qee QPD Qx7 Qb5 QY QT QU Qnm Qb0 Qan QaJ Qap QaF Qf1 QbK QgB QaU Qrs Qsi QG6 QQ Qab Q0I Q7W QZd Qai Qao QJ Qac QcPT QcOi QnS Qaa QaI QN QG Qam QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiYa sel input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDt x bs tx key \/Yd6 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->Yk6 x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
refine(Yim x en z _ _ _ _ _ sel(Yon x en _ _ _ _ _ sel eq_refl)_).
destruct Query as[Query|K].
2:{ destruct(Yf5 en bs tx key(proj2(proj2 Ien))
(YCV x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(YhQD sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz(proj1 Ien)Floor key Tx Bl Arg). }
assert(Q:YiDt en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnK x en _ _ _ _ eq_refl Tx)(YnK x en _ _ _ _ eq_refl Bl)). }
exact(YiFs sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiYb sel input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n YG<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->Yk6 x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5j op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiYa sel input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiYc sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeC op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yk6 x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysb a u e x z Yb0 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiYb sel input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a x addr Reg Key)).
Qed.
End Q9F.
Module QcXQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QKS QPD Qx7 Qb5 QT Qpg QU QPi Qb0 QaJ Qap QAU Qf1 QaU Qrs Qsi QQ Qab QcMF QVk Qai Qao QJ Qac Qah Q9F Qaa QN QG Qam QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiYd sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeC op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->Yk6 v fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ysb a u e v fin Yb0 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6y site=true).
{ unfold Yi6y;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi79 _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Y3f input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yi guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiYa sel input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcXQ.
Module QcXR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h Qxo QKS Qee QPD Qx7 Qb5 QT Qpg Qkh Qnm QPi Qb0 QaJ QZ Qap QbU QAU Qf1 QbK QaU Quu Qrs QpP Qsi QQ QbS QjI Qab Q7V Q0I Qai Qaf Qao QJ Qac Qah QcXP QcXQ Q9F Qaa QaI QN QG Qam QPe QiK Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiYe sel input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeC 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->Yk6 x fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(Ysb a u e x fin Yb0 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
exact(Yim x inner fin _ _ _ _ _ sel(Yon x inner _ _ _ _ _ sel eq_refl)
(YiYZ sel input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiYf sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->forall x p ls rt r z,reached(YeC op)e site x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yk6 x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YQV f W Ne Nw);contradiction.
- intros x p ls rt r z At En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiYc sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiYd sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiYe sel input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcXR.
Module QcXS.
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
Import Qxo QKS Qx7 Qb5 QT Qpg Qkh QPi Qb0 QaJ Qap QbU QAU Qbp Qf1 QaU Qrs QpP QQ QbS QjI QVk Qai Qao QJ Qac Qah QcRn Qaa QN QG QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YiYg sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->forall x p ls rt r z,reached(before_mark Yb0(Yi f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yk6 x z bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0.
refine(YiLF sel input ctxt s0 k lower a u e x0 ev rec Yb0 _ site f args bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Y3f input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcXS.
Module QcXT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcU Qxo QbcT Qc1N QKS QbcQ QTS QbRQ Qb5 QT Qpg QYF QPi Qb0 QaJ Qap QAU Qf1 QaU Qsi QQ QE1 QbRP Qab QcMD QbF2 Qao QJ Qac QcRo Qaa QaI QN QAs Qam QPe QbRO QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiYh sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ s(n2w op)) ->YH ev ->Yaz s ev rec ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YrM(YeC op)e P ->forall site x args p ls rt,reached(YeC op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->Yk6 x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgC6 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTM op Op)as(Cut&Only&Scan&_).
destruct(YgBk wcall wcx(YgV op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y87 _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrM(YKQ op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6r op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6t op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y87 _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YFh(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YgV op)site)eqn:Mk.
- apply YgBf in Mk;subst site;destruct Here as(_& <-).
apply(Y6t x ev ls Fe(proj1 Px));exact(Y6O x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTO op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgcV op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiLI(paid_tail op)_ e mid x(YgV op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(YgcP op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y6O x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(Yim x en t _ _ _ _ _ sel(Yon x en _ _ _ _ _ sel eq_refl)
(YhQG sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx(YnU x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2y(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcXT.
Module QcXU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL Q3h QCV Qxo QbXv Qc1J Qc1G QbbE QKS Qee QNO QSP Qx7 Qb5 QT Qkh Qax Qb0 QaJ Qap QbU QAU Qf1 QbK Qgv Qbn Qrs QpP QQ QjI Qab Q0I Q7o Qai Qao QJ Qac Qah QcXR QcXS QcXT QcP2 QcR7 Qaa QaI QN QG Qd3 QPe QiK Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYi sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->forall pre r,evaluate(YeC op,e)=(r,pre) ->YaX r ->Yk6 a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>Yk6 a y bs tx msg fence first sel).
assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaK in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkL.YeT a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Ykg a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa5.Yds in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypa x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(Yim a x z _ _ _ _ _ sel Lx(YhQ7 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgSY a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8D a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgQ Yb0 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiK5 start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(Yim a x z _ _ _ _ _ sel Lx(YhQC sel start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- assert(Wm:Ydx Yh4 name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiET x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(Ykg z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+refine(Yim a x z _ _ _ _ _ sel Lx _).
destruct(classic(name=strlit "warm_address"))as[->|Nw].
*destruct Lay as(_&_&Ix0&Handles).
refine(YiYh sel a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me Fe Fr Ex Arena RM Links W1 W2 _ Cb site x args p ls rt At Here Enter out z Eval Good).
exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix0)Links W1 W2)
(conj Ix0 Handles))).
*destruct Wm as[Wr|Other].
-- exact(YiYg sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wr Ne Nw Here x p ls rt out z At Ix Enter Eval Good).
-- refine(YiYf sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args(or_intror Other)Ne Nw _ _ Here x p ls rt out z At Enter Eval Good);destruct Other as[->|[_ ->]];intro Bad;discriminate Bad. }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(Yon a e _ _ _ _ _ sel Eq))
(conj(Yem a e ev MG Pb)Ah)).
Qed.
End QcXU.
Module QcXV.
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
Import HostMemory.
Import Qxo Q7E QbfQ Qee Qx7 Qb5 QY QT Qb0 QaJ Qap Qf1 QbK QaU Qrs QpP QaN QQ Qbk QcO6 Qai QJ Qac Qah QcXU QcPD QcP2 QcOL QeN Qkk QaI QN Qaq QG QiK Qau Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiYj input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->paid_ready e(YaA op) ->evaluate(Yi(YaA op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yi(YaA op))e(Yi guestFn_generic_call)en ->rjbL e ev rec en ->YAb en ->evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeC op,e)=(None,pre) ->caller_path Yb0 tgt v(Yi(YaA op))e ->Yy pre=Yy v ->Yy en=Yy v ->YEx v en ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->forall q,YB b len q ->memory mid q=memory en q) ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->forall q,YB b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(owns&R&Chain)Ready Run Flow Success ptr z InP b len Seg q InQ.
destruct(Chain ptr z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Loc:YQ7 ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);change(w2n Yz)with scratchStart in Lim;lia. }
assert(Mem:memory e=memory a)by exact(f_equal(@memory _ _)Fe).
enough(Keep:Yj t q 0=Yj e q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),Mem in Keep;exact Keep. }
refine(proj1(YiFC q 0 e t ev rec op r Op Me Fr Gap Loc _ Ready Run Flow _)).
- intros pre rr Pre Good.
split;[exact(proj1(YiEV input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0),Mem.
exact(proj2(YiYi(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre rr Pre Good owns R)b len q Own Logic.I Floor InQ).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Success en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ).
Qed.
End QcXV.
Module QcXW.
Import Qbg Qab QbS QaF Qks Qc1c QNr QbfI QdC QcNR QcXV Qaa QaV Qah QKS Qao.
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
Import HostMemory.
Import Qxo Q7E QbfQ Qee Qx7 Qb5 QY QT Qb0 QaJ Qap Qf1 QbK QaU Qrs QpP QaN QQ Qbk QcO6 Qai QJ Qac Qah QcXU QcPD QcP2 QcOL QeN Qkk QaI QN Qaq QG QiK Qau Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiYk input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->sourceBase<=w2n bs ->
(forall pre v tgt,evaluate(YeC op,e)=(None,pre) ->caller_path Yb0 tgt v(Yi(YaA op))e ->Yy pre=Yy v ->Ybv pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgjQ e pre ev bs tx msg fence first) ->evaluate(Yi(YaA op),e)=(r,t) ->Yaf r ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->forall q,YB b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Base Carry Run Flow.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
refine(YiYj input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain _ Run Flow _).
- intros pre v tgt Pre Path Data.
destruct(Carry pre v tgt Pre Path Data)as(Tables&Journal&Key).
exact(YYv e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ.
destruct(Carry pre v tgt Pre Path E1)as(Tables&Journal&Key).
pose proof(YYi e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(Yn _ _ _ _ _ _ Rl Hit)as At.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))as Time.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P Time Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
destruct Chain as(owns&R&Ch).
destruct(Ch ptr z InP b len Seg)as(Own&Floor).
pose proof(proj1(YiYi(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
rewrite(f_equal fst Same:memory en=memory pre).
refine(proj2(YhQf pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>True)input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Dt Bt owns Rp)b len q Own Logic.I Floor InQ).
unfold Ybo;rewrite Call;exact Time.
Qed.
End QcXW.
Module QcXX.
Import QcXW QO5 QvE Qkg Qan Qbg Qab QbS QaF Qks Qc1c QNr QbfI QdC QcNR QcXV Qaa QaV Qah QKS Qao.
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
Import HostMemory.
Import Qxo Q7E QbfQ Qee Qx7 Qb5 QY QT Qb0 QaJ Qap Qf1 QbK QaU Qrs QpP QaN QQ Qbk QcO6 Qai QJ Qac Qah QcXU QcPD QcP2 QcOL QeN Qkk QaI QN Qaq QG QiK Qau Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiYl input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybv pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->evaluate(Yi(YaA op),e)=(r,t) ->Yaf r ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->forall q,YB b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run Flow.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiYk input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain(N.le_trans _ _ _ Base(proj1 Lay))_ Run Flow).
intros pre v tgt Prefix Path Data.
refine(YiEX input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix _).
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&L).
unfold YeC in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia.
Qed.
End QcXX.
Module QcXY.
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
Import HostMemory.
Import Qxo QbfI Qee Qkg Qb5 QY QT Qb0 Qes QaJ QcNR QaF Qf1 QbK Qaj Qbn Qrs QQ QbS QbO Qbk Qab QcO6 Qai QJ Qac QcR1 QcXN QcXO QcXX QcPD QcP2 QvE QcR3 QcR2 QO5 QeN Qaa QaI QN QdC QG QiK Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YiYm input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybv pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->forall pre rr,evaluate(YeC op,h)=(rr,pre) ->YaX rr ->YN3 a pre ev) ->Y7O op YA a a ev rec tail.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Cells.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached YA a(Yi(YaA op))e ->Yl e=Yl a ->QcO6.paid_ready e(YaA op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEX input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(YYv e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
assert(All:YiJv op a ev rec tail).
{ refine(YiYX input ctxt s0 k lower a u op ev rec root stack tail l D U P Site Body Low Op Nest X Arena _ Ready Cells _).
- intros e pre Rl Fe Prefix.
exact(YiYY input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix).
- intros e y r Rl Fe Run Flow.
refine(YiYl input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail y r
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run _).
destruct Flow as[(v0& ->)|(err& ->)];[exact Logic.I|reflexivity]. }
split.
- intros h y r At Eq Run;exact(All h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Stack:Yaz y ev rec).
{ pose proof(path_mapped _ _ _ _ M At)as Mh.
refine(proj2(YiFD h y ev rec op _ Op Mh Fr Gap _(Ready h At Eq)Run eq_refl _)exn eq_refl).
- intros pre rr Pre Flow.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory a)).
rewrite Slot.
exact(YiEV input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site At Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Flow).
- intros en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(Yn _ _ _ _ _ _ At Inner)as Hit.
destruct(YiAT input ctxt s0 k lower en mid ev rec D(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Hit)(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent. }
destruct Stack as((V&C&E&_) &_).
exact(conj V(conj C(conj E(All h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcXY.
Module QcXZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import extra.
Import alist.
Import QcLP Qbe QT QU Qnm QaJ Qap QbEa Qbp Qaj QaU QcLQ QjX QrR QpP Qsi QQ QbS Qab QVS Qai Qao QJ Qaa QXZ QaI QN Qb9P QkC QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Definition Y6R root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->rjbL o ev rec z/\forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.
Theorem YiYn input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YRx en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi42 x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfaB input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
exact High.
Qed.
Lemma YiYo input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->Y6R(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi47 input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiYn input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Ypi o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yh)in Look.
exact(YhT(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiYp input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y6g(set_locals ls(dec_clock x))) ->Y6R(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3s input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YIW input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yh)in Look.
exact(YhT(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcXZ.
Module Q4T.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h Qxo Qee QPD Qx7 Qb5 QT Qpg Qkh QPi Qb0 QaJ QZ Qap QbU QAU Qbp QaF Qf1 QbK QVD Quu Qrs Qsi QQ QbS QjI Q7V Q0I QVk QcME QcMG Q7W QZd Qai Qaf Qao QJ Qac Qah QcXZ QcRh QcRi Qaa QaI QN QG QPe QiK Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiYq(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->Y6R(before_mark Yb0(Yi f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiYo input ctxt s0 k lower a u e o ev rec Yb0 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiYr(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->Y6R(before_mark Yb0(Yi f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
refine(YiL8 input ctxt s0 k lower a u e o ev rec Yb0 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiYs(o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->
(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->Y6R(YeC op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeC op)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi6x input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter). }
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(YgBa input ctxt s0 k lower a u e o ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here Seeds
x p ls rt r z At Ix Enter Run Fl).
- exact(YiLA _ e o ev rec site args Me Fr Gap Here Seeds
x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiYp input ctxt s0 k lower a u e o ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YKy op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(YiYr o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(YiYq o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Q4T.
Module QcXa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL Q3h Qxo QbXv Qee Qx7 Qb5 QY QT Qkh Qax Qb0 QaJ QZ Qap QbU Qf1 QbK Qgv Qbn Qrs QpP QQ QjI Qab Q7o Qai Qao QJ Qac Qah Q4T QcR3 QcR7 Qaa QaI QN QG Qd3 QiK Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYt input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->forall pre r,evaluate(YeC op,e)=(r,pre) ->YaX r ->YN3 a pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaK in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkL.YeT a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgSY a ev ev ev ev ev ev rec q Fr Gap Cls Hand(fun _=>True)(fun _ _ _ _=>Logic.I)e pre _ r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &_) &B&A)Enter Eval Good.
assert(Keep:Y8D a ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgQ Yb0 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
exact(YiK5 start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good).
- assert(Wm:Ydx Yh4 name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
destruct(YiYs x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &K).
destruct Watch as(_&Bank&Slot).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(K q(proj1(proj2(proj2 Cls))))Slot)]].
assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply K.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(Bank base cap E F). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))Logic.I)
(conj(Yem a e ev MG Pb)Ah)).
Qed.
End QcXa.
Module QcXb.
Import QcRf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Quz QfL Qee Qdb Qes QaJ QcW FrameIterationWork Qba QbZ Qak QbV QbK Qaj Qbx Qa1 QQ QaK QbO Qje Qab Qku Qai QaE Qcr QJ Qac QcR1 Qkq QeX QcXY QcXa Qmq Qtf Qj3 QkG QeN Qaa QaR QN QjE QG Qat Qd3 QnR Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiYu input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->YA4 start lower ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi5 head msg owns) ->YiL5 start head lower bs tx msg fence first Live(fun x=>Ynz bs tx msg fence first x/\YoC head bs msg x).
Proof.
intros D start U P At Paid RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yem x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail C Keys Saved).
- refine(Yuj head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yuk head bs msg x ev rec tail Targets C Missing). }
pose proof(YfP bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(YpC bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yic a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
refine(YiYm input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U P Site Body Low Lop Nest X Arena Lay Links W1 W2 Pb Tables Targ Chain Jname _ _).
- intros h AtH En pre Prefix Time.
pose proof(YBr(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Pb Arena h pre AtH En Prefix Time))).
- intros h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(YiYt input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Hit))Eq Fr Gap Ex Arena Lay Links W1 W2 Pb Tables Targ).
Qed.
End QcXb.
Module Qsy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QkQ Qi8 QqY Qar Qba Qbx Qa1 QaK Qai QJ Qac QcRt Qjk Qkq QtR QcRf QcRe QcXb QcRs Qtf Qj3 QkG QaR QN QjE QG Quj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YZL(start:S)lower:=forall head bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop),let Active:=fun x=>Live x/\Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x in
let Aux:=fun x=>Ynz bs tx msg fence first x/\YoC head bs msg x in
reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi5 head msg owns) ->YA4 start lower/\YzY start lower/\Ymg start lower/\
YiLO start head lower/\YiLM start head lower bs tx msg fence first Active/\
YiL5 start head lower bs tx msg fence first Active Aux/\
YiL3 start head lower bs tx msg fence first Active Aux.
Lemma YiYv input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YA4 start lower ->YzY start lower ->YiBp start lower ->YgBQ start lower/\QtR.payment_rejected start lower ->YZL start lower.
Proof.
intros D start U P Warm Paid Cr Launch Dispatch head bs pl rows n bo arr tx log buf msg fence first Live Active Aux At Source.
assert(RootAt:forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Active x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ intros x Past _ _(H&Head);exact(proj2(proj2(proj2 Head))Past H). }
pose proof(fun x(H:Active x)=>Source x(proj1 H))as Heap.
refine(conj Paid(conj Cr(conj Warm _))).
refine(conj(YiLP input ctxt s0 k head lower D U P At Launch Dispatch)(conj _(conj _ _))).
- refine(YiLN input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P _).
intros x Past On Time H;pose proof(proj2(proj2(proj2(proj2(RootAt x Past On Time H(dec_clock x)eq_refl)))))as J.
exact(conj(proj1 J)(proj1(proj2 J))).
- exact(YiYu input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Paid RootAt Heap).
- exact(YiL4 input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Warm Cr RootAt Heap).
Qed.
End Qsy.
Module QcXc.
Import QuE Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QTF QbbE QbXy QbXx QbY4 QT Qfa Qb0 QaJ Qap QaF QEr Q0E QaD QbG QaU Q8y Qbn QpP QaN QQ QbS QjI Qab Qai Qcr Qpa QJ Qac Qah Qny QhD Qk7 Qaa QN QG Qks Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYw input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdo.account_snapshot s x bs tx in(forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre) ->
(forall pre en mid,evaluate(YdM(Yi f0),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi f0)h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->YrS pre t ev ->Layout t/\Ycl t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(Ykg pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:YkD pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split|exists ev,rec;auto].
+exact(YiTX cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L).
+exact(Ych s pre t bs tx Snap(YiTg cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path)). }
assert(Args:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfSq op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP L(ex_intro _ _ eq_refl) (One eq_refl))as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(One eq_refl)Pin)
(YdX s mid t bs tx(One eq_refl)Snap)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgSh h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycl t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfSr op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L);exact(Reject t LiveP L(YYE t ev)). }
destruct(Prefix pre None Run I)as(LiveP&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgSn h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QcXc.
Module QcXd.
Import QuE Qdo.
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
Import Qbd8 Qbcu Q5T QbmG Qbe1 QbmQ QT Qb0 Qan Qap Qbg QbV Qf1 Qaj QaD QpP QQ QbO Qbk Qab Qpa QJ Qah QhD QqA Qk7 Qaa QN QG Qks Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYx input ctxt s0 k op(h pre en mid:S)ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi(YaA op))h ->
(op=244 \/op=250) ->evaluate(YdM(Yi(YaA op)),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi(YaA op))h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->YoH en ev rec ->YaM en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yo mid stop ->aligned 3 stop ->w2n stop<=w2n Yz ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydu cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdo.account_snapshot pre mid bs tx.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Hz Al Lim Front Before After LayoutPre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y8 en).
{ unfold Y8,YaK;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
pose proof(Ygdk en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgeO en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygyl en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Yggm en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygz4 input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
split.
- refine(YKH cacheTag pre mid top stop bs pl rows n bo arr tx log buf msg fence first ws kb X
Htop Hz Al(conj Growth Lim)Dom Byte _ Before After Mem LayoutPre).
intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- exact(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre mid top LayoutPre Htop Dom Byte Mem).
Qed.
End TrackCache.
End QcXd.
Module QcXe.
Import Qdo.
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
Import Q5T QY QT Qh5 Qb0 Qes Qan QaJ QbV Qf1 QaD QaU Qbn QpP QQ QbO Qbk Qai Qcr QJ Qac QcXc QcXd QhD Qk7 Qaa QN QG Qi1 Qae Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYy input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdo.account_snapshot s x bs tx in(forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\(result=None ->Yj pre ev 88=Yj s ev 88)) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Prefix.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YiYw cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre en mid E Data At Args Launch Live(Q&Snap) (v&Ret)Fin.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(Yep pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:YoH en ev rec).
{ intros p Cell;apply(YOQ s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))eq_refl).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaM en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YpA s en ev rec _ _ Chain(proj1(YpS _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yo mid stop)by(change(Yo(Yl mid)stop);rewrite<-Fin;exact Ptr).
destruct(YiYx cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X
D(Yn _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N End Al Max Front Before After Q)as(Pin&Post).
exact(conj Pin(Ych s pre mid bs tx Snap Post)).
Qed.
End TrackCache.
End QcXe.
Module QDt.
Import QuE Qdo.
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
Import QmH QCV QLP QIy QSP QY QT Qd2 Qb0 Qes Qan QaJ QZ Qap QbU QbV Qf1 QbK QaD QaU Qgv Qbn QpP QQ QjI QbO Qab Qai Qcr Qao QJ Qbu Qac Qah Qny QcXe QhD QvA Qk7 QN QG Qd3 QkJ Qae Qau Qad Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYz(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->
(i=88) ->let a:=(ev+n2w i)%w in
YlY ev rec a/\YeF ev rec a/\YL1 ev a/\
w2n rec<=w2n a/\cellP s ev rec a(memory s a).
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
Local Opaque evaluate Yh guestAst.
Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Ypo h x ev).
Definition YUP(x:S):=
((YkD h x bs tx msg fence first ev rec(ev+n2w 88)%w/\Extra x) /\Yad x ev/\Y8 x) /\
record_words h x rec.
Definition YiZ0(root:prog 64)site f args:=forall x p ls rt rv z,reached root h site x ->YUP x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->YUP z/\Qdo.account_snapshot x z bs tx.
Lemma YiZ1 f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz h ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad h ev ->Y8 h ->Layout h ->
(forall site f args,Ydx Yh4 f=true ->YN site f args ->YiZ0(YdM(Yi f0))site f args) ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\Qdo.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiYz h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Qdo.account_snapshot h x bs tx).
assert(Move:forall x y,Ypa x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yyv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Ych h x y bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((YkD h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y8 pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Ych h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yjd h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
Lemma YiZ2 input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
(forall site f args,Ydx Yh4 f=true ->YN site f args ->YiZ0 h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(YdM(Yi f0))site f args) ->
(Layout t/\Qdo.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Wr.
refine(YiYy cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp _).
intros pre result E Fl.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
assert(Ah:Y8 h)by(unfold Y8,YaK;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
destruct(YiZ1 h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yep s h ev rec MG(proj1 Inv))Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Ych s h pre bs tx(YdX s s h bs tx Eq(Yjd s bs tx))Snap))_));intro;rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
Qed.
End TrackCache.
End QDt.
Module Q7F.
Import QQZ QcVt Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV Qxl Q37 Qfo QTS QbmK QGC QEP Qar QY QT Qcx Qap QaD QaU Qsi Qk3 QQ QJ QDt Ql9 QN Qas Qam Qad Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiZ3(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:let builder:=BuilderKeyBuffer buf in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YFh(set_locals ls(dec_clock x))ev ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qdo.account_snapshot x z bs tx.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key(((Wx&Layout&High) &Bf&Ga) &Rx).
pose proof(proj1(proj2 Wx))as St.
destruct(YiYz x ev rec 88 Fr Gap St eq_refl)as(K&_&Unt&Lev&Cell).
set(a0:=(ev+n2w 88)%w)in*.
assert(Clear:Yex ev rec a0).
{ refine(conj K(conj Unt(conj Lev _)));unfold a0;split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Layout as(Rt&item&address&items& (Placed&Cache) &Gaps&Loc&High0&Saved&Sep).
assert(Seed:YuH x bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)ev rec a0 x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y4q x bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)x z ev rec a0 args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as(((Pres&Stack&Bank&Keep) & (R&C) &_) &BG).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y en z ex(proj1 M)Body). }
pose proof(proj1(proj1 St))as Act.
pose proof(YOb x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)as Ry.
pose proof Ry as(a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR en bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj en ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
pose proof(QGC.warm_address_above en z ev a hp addr rv Fr M Act S168 Row Hp Lim Arg Body)as Above.
assert(S152:Yj en msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
split.
2:{ exact(Ych x en z bs tx(YdX x x en bs tx eq_refl(Yjd x bs tx))
(YiWB en z ev bs pl rows n bo arr tx log builder msg fence first a addr rv
Fr RM M Act S168 S152 Arg Body)). }
split.
2:{ exact(Yqt h x z rec Rx(YRr x z ev rec St Gap Above)). }
split;[|exact BG].
split.
- split;[exact(Yqf h x z _ _ _ _ _(proj1 Wx)Pres)|].
exact(conj Stack(conj Bank(eq_trans Keep(proj2(proj2(proj2 Wx)))))).
- split.
2:{ intros q End;rewrite<-(High q End);apply Above;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;change(w2n Yz)with scratchStart;lia. }
destruct(Pres X Rt)as(more&T&Inc).
split;[exact(Yej z bs tx msg fence first X more T Inc)|].
exists item,address,items;refine(conj(conj _(C ws item kb Cache))(conj Gaps(conj Loc(conj High0(conj(R items Saved)Sep))))).
destruct(Yla x ws bs item(proj1 Cache)Placed)as(Low&Top).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Bound;apply(Ygyq en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M Act Fr Ry Arg Body Low Top q);lia.
Qed.
Lemma YiZ4(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:let builder:=BuilderKeyBuffer buf in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YFh(set_locals ls(dec_clock x))ev ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key Inv.
exact(proj1(YiZ3 h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r
M Fr Gap Before After Root Enter Body Fl Key Inv)).
Qed.
End TrackCache.
End Q7F.
Module Q8e.
Import Qar QQZ QcVt Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL Qij QbVj Q37 Qo3 QY Qag Qh7 QZ Qap Qye QaD QaU QQ Qi2 Qxn Qao QJ QDt QqA QN Qdv QG Qae Qam Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiZ5(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\Qdo.account_snapshot x t bs tx.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
pose proof(Yqt h x t rec Rx(Y3Y start x t site ev rec args p ls rt r Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl))as KeepRec.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split.
2:{ pose proof Layout as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_).
refine(Y1B x t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom Be _).
intros a _ End _ _;apply Low;exact End. }
split;[|exact KeepRec].
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 \/i=168 \/i=176 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split;[|exact(conj Bz Az)].
split.
2:{ split.
- pose proof Layout as(_&item&address&inner& (_& (hp&Ptr&Al&Max&_) &_) &_).
assert(Pt:Yo t hp)by(unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr).
refine(YKH cacheTag x t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Pt Al(conj(N.le_refl _)Max)Dom Be _ Before After _ Layout).
+intros key[<-|[<-|[<-|[<-|I]]]].
4:exact(Yar _ _(proj1 ws_pointer_after_init) (Yda,u) (proj1 M)eq_refl _ _ Body).
4:apply K;cbn in I|-*;tauto.
all:match goal with|- FLOOKUP _ ?key=_=>destruct(proj1(Forall_forall _ _)expand_counter_frame key ltac:(cbn;tauto))as(Closed&Ok);exact(Yar key YdGy Closed(Yda,u) (proj1 M)Ok _ t Body)end.
+intros q _ End;apply Low;change(w2n Yz)with scratchStart in Max;lia.
- intros q End;rewrite<-(High q End);apply Hz;[lia| |];intro E;subst q;rewrite Off in End by lia;lia. }
split.
- refine(Yqf h x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Ytw x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|rewrite<-Cell;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
Lemma YiZ6(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After Inv.
exact(proj1(YiZ5 start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r
Cs Root Here M Fe Gap Enter Body Fl Before After Inv)).
Qed.
End TrackCache.
End Q8e.
Module QcXf.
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
Import alignment.
Import Parameters.
Import QT Qkh Qes Qan QaJ QbU QbV Qf1 QbK QaD QaU QQ QbS QjI QbO Qab Qai Qcr Qao QJ Qac Q8e QDt QhD Qk7 Qaa QG Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiZ7 input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let Q:=YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->reached(YdM(Yi f0))h site x ->YN site f args ->reached YA s p(set_locals ls(dec_clock x)) ->Q x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z/\Qdo.account_snapshot x z bs tx) ->
(Layout t/\Qdo.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q Wr.
refine(YiZ2 cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args Name Here x p ls rt rv z Visit Ix Enter Body Good.
destruct(YgQ Yhd _ _ _ _ _ _ _ _(reached_root(Yi f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yi f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ymj in Name;cbn[Yh4 List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiZ5 cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(Yn _ _ _ _ _ _ Hit At)Ix Enter Body Good(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcXf.
Module Q8r.
Import Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiZ8(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ s(n2w op)) ->YH ev ->Yaz s ev rec ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->forall site x args p ls rt,reached(YdM(Yi f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YfV x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
YFh(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgC6 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBk wcall wcx(YgV op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y87 _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5I op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5H op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y87 _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YFh(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YgV op)site)eqn:Mk.
- apply YgBf in Mk;subst site;destruct Here as(_& <-).
apply(Y6t x ev ls Fe(proj1 Px));exact(Y6O x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTE op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi5H op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site YfbR price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiLI(YdGu op)_ z mid x(YgV op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(YgcI op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y6O x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
Lemma YiZ9 input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let Q:=YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached YA s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yb8 x z bs tx msg fence first/\Layout z/\Qdo.account_snapshot x z bs tx) ->
(Layout t/\Qdo.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Yid op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y7F input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiZ7 cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiZ8 s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiZ3 cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydx Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiLB input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Yb8 x z bs tx msg fence first/\Layout z/\Qdo.account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yqf h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(YdM(Yi f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(Y9S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Q8r.
Module Q65.
Import QQZ Q5V Qdo.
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
Import Parameters.
Import QwN Q55 QNO Qb6 Qar Qb5 QT QU QEB Qnm Qes QaJ Qap QbV Qf1 QbK Qaj QaD QaU QVD QrR Q7x Qrs QRH Q88 QpP QG6 QQ QbS QbO Qab Qai Qcr QJ Qb8 QeI Qgl Qac Q8r Qny QcRm QcVx QhD QqA Qaa QaI QN QG Qaz Qae Qam QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Lemma YiZA input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys YiW ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->YNK ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(YiW,ex)=(Some(panSem.Return v),ef) ->Ydu cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yb8 ex ef bs tx msg fence first/\
Ydu cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
split.
{ intros own R;exact(proj1(YiLE X input ctxt s0 k ex ef v lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run own R)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Layout:=fun x:state 64 HostMemory.HostMemory=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(Y13 ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\account_snapshot ex y bs tx)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx&Snap);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|exact(Ych ex x y bs tx Snap(Y6x x y bs tx(f_equal fst E)Dom B))].
refine(YiTX cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap);split;[exact(Yi3V x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
split.
2:{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Ych ex x y bs tx Snap(YiTe x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
refine(YKH cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiW ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3R input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypi ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdO ex en _ _ eq_refl Idx)Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiWJ cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X
D Sys(Yn _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work(ex_intro _ target(conj Sponge(conj Order(conj(conj(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(Yi9 ex en _ _ eq_refl Cache)(YdO ex en _ _ eq_refl Idx)))
(conj eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
exact(conj Lz(Ych ex en z bs tx(YdX ex ex en bs tx eq_refl(Yjd ex bs tx))Wz)). }
exact(conj W(conj Buf(YgBZ input ctxt s0 k lower en z ec _ D U P Re Yi3S Yi3T Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiZB input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached YA s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yb8 x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yh)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
destruct Enter as(vs&_&Found&_).
enough(Post:Yb8 en z bs tx msg fence first/\Layout z/\account_snapshot en z bs tx).
{ exact(conj(YeO x en z _ _ _ _ _(Ya4 x en _ _ _ _ _ eq_refl)(proj1 Post))
(conj(proj1(proj2 Post))(Ych x en z bs tx(YdX x x en bs tx eq_refl(Yjd x bs tx))(proj2(proj2 Post))))). }
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiWJ cacheTag input ctxt s0 k lower s en z rv bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiZA input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi3U en z ex C Eval).
Qed.
Lemma YiZC input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached YA s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yb8 x z bs tx msg fence first/\Layout z.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
destruct(YiZB input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res&Post&_).
exact(conj Res Post).
Qed.
Lemma YiZD input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->
(Layout t/\Qdo.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena builder RM Lay Links W1 W2.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
refine(YiZ9 cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 _).
exact(YiZB input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap).
Qed.
End TrackCache.
End Q65.
Module QcXg.
Import QAh Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quz QfM Qar Qes QaJ FrameIterationWork QbZ QbV QbK Qaj QO7 QQ QbO Qab QjN Qku Qai QJ Qgl Qac Q65 Qfm Qny Qie Qid QhD Qtf Qx1 QaR QN QG Qd3 Qae QnR Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiZE input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybk(Ya0(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yl y=Yl u ->Y7 y bs tx msg fence first owns ->receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->YhW bs pl rows n bo arr tx log buf msg fence first x ->YaM x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Y8 a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydu cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdo.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_)
(_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycm a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(Yy9 input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(Ymz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaM a ev rec tail)by exact(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;right;now right).
refine(YiW3 cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiZD cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed(Yem x a ev eq_refl Buf)Arena RM Lay Links W1 W2).
intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yo(Yl t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
Qed.
End TrackCache.
End QcXg.
Module QcXh.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Theorem YiZF sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yeo d ->reached Yeo d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yeo d p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC boot))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y5G input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiTp input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKN s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb8 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0x input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
pose proof(YiKN g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ YeW g bs ca \/Ye6 g tx 8 20 ca/\Ye6 g bs 72 20 ca).
{ destruct(Ywn bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Yf5 g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiTn input ctxt initial k lower Yeo d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ych s g z bs tx(YdX s s g bs tx E(Yjd s bs tx))
(Y7x input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Snap).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yal _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yal _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiTp input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ych s z u bs tx Snap(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Ydu cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKH cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(ReadTx:YoB tx ca \/Ycb u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgzT u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&Move&_&Early).
assert(Gap:YtZ log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YV in*;tauto. }
destruct(Yla u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiYL bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot u last v ca inner ws item kb
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YLg _ _ _ _ _ _ _ Ku)Body)as(Slast&Rend&Cend).
split;[|exact(YdX s last t bs tx End(Ych s u last bs tx Su Slast))].
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
split;[exact(Move sel RT)|].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhe u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
Theorem YiZG sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->w2n(YE bs)+64<=w2n log ->let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yh)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc4 Yd4 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(YiZF sel ws kb input ctxt initial k st s t ca lower bs pl rows n bo arr tx log buf msg fence first ret
D Init(Yn _ _ _ _ _ _ From Rd)U P M I Addr K J Floor Call Time Seed).
Qed.
End TrackCache.
End QcXh.
Module QcXi.
Import QcXh Qdo QuE.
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
Import QbI QZc Qhe Qyf Qee Qb6 QeH Qar QT QU Qkd Q6I QEJ QcMn QyZ QcMe Qlx QaJ Qap Qbp QaD QaU Qsi QQ QbS Qfb Qab Qai Qao QJ Qb8 Qac QcNX QcV3 QcRT QDe QcVE QcOg Qny QcOh QhC Qaa QN QdC SiteTracker QG Qaz.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiZH sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcT/\root=before_mark Ysu YcT) ->reached YbF en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YH4 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->Yhn root h(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(YiKo input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNA x site _ args p ls rt Here Enter)).
- exact(proj2(Ysb a u h x z Ysu YcT site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8t h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKn x child bs pl rows n bo arr tx log builder msg fence first(YiAk h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QZc.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qee.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(Qb6.Ya4 x c _ _ _ _ _ eq_refl)Created)).
destruct(YiZG cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv
D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ych a x z bs tx Snap(Ych x c z bs tx(YdX x x c bs tx eq_refl(Yjd x bs tx))Step))).
Qed.
Theorem YiZI sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJF a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjQ en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbF,en)=(r,t) ->Yaf r ->let Q:=Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists m last,reached YbF en YcT m/\Q m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last/\
(exists child,YH4 m child msg) /\
(forall site args,YN site(strlit "increment_nonce")args ->Yhn(before_mark Ysu YcT)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5Y en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbF en YgO w ->YiDo msg a w ev).
{ intros w At;exact(proj2(YiDq input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbF en branch h ->(branch=gc_col \/branch=YcT) ->exists child,YH4 h child msg).
{ intros branch h At Kind;refine(YiDn msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDp msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiZH sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiUK cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcT m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End TrackCache.
End QcXi.
Module QcXj.
Import QcXh Qdo QuE.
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
Import Qhe QNO Qcf QsL Qar QAB QjF Qkg QkU Qqi QT QU Qkd Q9f Q6I QyZ QcLW Qkh Qav Qlx QaJ Qap Qbp Qaj QaD QaU QCF Qbn QaN QQ Qfb Qab Qai QfZ Qao QJ Qb8 Qac Qah QcRV QDe QcXi QcOU Qny QhC Qaa QN QkC SiteTracker QG Qaz QR9 QnT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ysu YcT).
Lemma YiZJ sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->Yhn(before_mark mark body)h(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(YiKq input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywm _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdO1 start a YA lower site' x args Map(Qav.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJt(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YWj(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YQy(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
split;[|exact(Ych a x z bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiTX cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YBX x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.
Theorem YiZK sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJF a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjQ en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbF,en)=(r,t) ->Yaf r ->let Q:=Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists h z w last v,reached YbF en YcT h/\Q h/\Yl t=Yl z/\
evaluate(YcT,h)=(r,z) /\reached YcT h YhV w/\Q w/\
evaluate(YhV,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiZI cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->Q pre).
{ intros pre v Prefix Good.
refine(YiU7 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h pre _ v YS4
YiDG Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiZJ sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ysu YcT site args
D Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ysu(Seq YhV(panLang.Return(panLang.Const(n2w 1))))w YcT h/\
reached YbF en(Seq YhV(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhV(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDJ _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiU2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After z t Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiU2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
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
+exfalso;exact(YiDH w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End QcXj.
Module QcXk.
Import QuE Qdo QVL.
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
Import QkL Qbcb QCV QSa QbcI QbcH QbcD QIy QcM6 Qan Qap QbK QaD Qcd QQ Qab QhD QqA QN Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiZL(x:S):=
(((YkD e x ev ev ev ev ev ev rec watch/\
(Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot e x bs tx)) /\
Yad x ev/\Y8 x) /\record_words e x rec).
Lemma YiZM second early:w2n rec<=w2n watch ->mapped e ->Yb5 e Yc9 Yc8 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y3Q(creation_cut early second)e(YiZL).
Proof.
intros Level M Layout Floor Fe Gap Front Before After.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as((((_&Cell) &Ix&Snap) &Buf&Ga) &Words).
destruct(Ygav x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YKH cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:QkL.YeT e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:Qdo.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ych e x z bs tx Snap(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz Sz))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck e en second _ M Layout(Ygbl early second e en f args Visit))as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbx x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QcXk.
Module QcXl.
Import QuE Qdo QVL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QkL QHs QHV Qee Qar QY QT QcM0 QcLz QcM5 QcM9 Qnm Qan QaJ QZ Qap Qaj QaD QgB QYH QpP Qsi QQ Qa6 Qs4 Qn5 Qab QVS Q6i Qai Qao QJ Qbu Qb8 QcXk QWO QcPT Qny QnS Qaa QN QkC QG Qam.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiZN sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi guestFn_op_create)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcF(creation_prefix false)e(YiZL cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Seed&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi3s input ctxt s0 k lower a u e x ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5s start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(Ysb a u e x z Yjk(Yi guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6I start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi5r start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yis x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YIW input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:YeT e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key/\ YeW c bs key \/Ye6 c tx 8 20 key/\Ye6 c bs 72 20 key).
{ destruct(Ywn bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Yf5 c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YoS c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left]. }
destruct(YiTo input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items key rv ws item kb
D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post&Next).
split.
2:{ exact(Ych e x z bs tx Snap(Ych x c z bs tx(YdX x x c bs tx eq_refl(Yjd x bs tx))
(Y7x input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor(proj1 Ic)key Mode Addr))). }
split.
+exact(proj1(YiFs sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(Ywn bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QcXl.
Module QcXm.
Import QuE Qdo QVL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QHs QbbE QbcD Qee QSP Qar QcM9 Qkh Qav Qd2 Qes Qan QaJ Qap QbK Qaj QaD QaU Qgv QbEM Qcd QYH Qbn Quu Qrs QpP QQ Qa6 QbO Qab Qai Qao QJ Qb8 Qac Qah Q8e QcR8 QcXl QcXk Qny QDt QcR7 QhD QvA Qaa QN QG Qt7 Qau Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->YiZL cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YiZL cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiK5 start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiK7 start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YiYz x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:YeT x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(YiZ5 cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as((((_&Stored&_) &_) &_) &Step).
assert(Empty:YeT e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Ych e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.
Lemma YiZO sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->forall q,Yex ev rec q ->YeF ev rec q ->cellP e ev rec q(memory e q) ->YiZL cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot e x bs tx).
assert(Shift:forall x z,Ypa x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap);split.
- exact(Yyv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ych e x z bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)). }
refine(Ygbm e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiZM cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf
Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiZN cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:YeT e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yjd e bs tx)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.
Lemma YiZP sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Ydu cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target pre r Run Flow.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(Ykg e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa5.Yds in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YiZO sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap) &_) &_).
exact(conj Stored(Ych a e pre bs tx(YdX a a e bs tx Ea(Yjd a bs tx))Snap)).
Qed.
End TrackCache.
End QcXm.
Module QcXn.
Import Qdo QuE.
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
Import Q0m Qhe QBp QKS Qee QIy QNO Qar QY QU Qkd QcMZ Q6I QWN QyZ Qes Qlx Qan QaJ QbK Qaj QEr QaD QaU Qgv QRl Qbn QrR Quu Qrs QQ QbO Qab Qai Qce QJ Qb8 Qac Qah QcOm QcRB QDe QcXj Q8i QcXm QwO Qny QDh QcR3 QhD QeN Qaa QN QG Qaz Qt7 Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiZQ sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->w2n(YE bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->YIJ d e ev rec ->evaluate(Yfj d,e)=(r,t) ->Yaf r ->
(forall en,reached(Yfj d)e YbF en ->YJF a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152) ->
(forall w last v,reached YA a YhV w ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->YvB w msg ->evaluate(YhV,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Ydu cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot w last bs tx) ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_&_&Setup)Run Flow Sender Child.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YiZP cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
pose proof(YiKC root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YPv e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXS d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YN3 a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfp pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(Yim a pre en _ _ _ _ _ _ Pass(Yon pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(YdX a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(YbF,en)=(rr,mid) ->Yaf rr ->
(Ydu cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot a mid bs tx) /\
(Ya5 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ysp a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(Yg6 e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(YiZK cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init(conj Ben Sen))BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yqp rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiE1 input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_&Ret)|(_&Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(Child w last v(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))Iw Launch Test ChildCase)as(Blast&StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast)
(YdX a last mid bs tx Exit(Ych a w last bs tx(proj2(proj2 Iw))StepChild))). }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+destruct(Step _ Throw eq_refl)as((Pin&Snap) &_).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin)
(YdX a mid t bs tx Back Snap)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWN.frame_set_var mid _ val _).
assert(Out:Ydu cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out))
(YdX a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid&Smid) &Alt).
pose proof(YdX a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex&E)]].
*assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr(Yh7 mid post ev rec(f_equal(@Yy HostMemory.HostMemory)F)St)Tail Go)as Refund.
exact(conj(YiTX cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost)
(Ych a post w bs tx Spost(YiTg cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q post w _ Hs Tail)as(ret& ->).
split;[|exact(YdX a post w bs tx ltac:(rewrite(QEr.started_skip post w ret Hs Tail);reflexivity)Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(QEr.started_skip post w ret Hs Tail);reflexivity)Bpost).
*discriminate E.
Qed.
End TrackCache.
End QcXn.
Module QRz.
Import QuE Qdo.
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
Import QFa QbeK QxN QI1 QbmU Qar Qcs Qag Qci Qav QcR Qan Qap QaF Qaj Qco QaD QfX QQ QgI QRP QdG Qaf Qao QJ Qbu QhD QqA Qaa QN QdC QG QkT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiZR input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->forall site args,YN site(strlit "run_precompile")args ->YcF prologue p(fun u=>(Ready u/\Step u) /\account_snapshot p u bs tx)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At((Init&Old) &Snap)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YYn x y(strlit "run_precompile")args Yhh ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:Ygg en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:Yhm Yhh=true)by(vm_compute;reflexivity).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Yhh,en)Hit Pure _ _ Run(YZt r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_&item&address&inner& (_&Cache) &_).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
exact(YgzE input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(Ych p x y bs tx Snap(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].
split.
- exact(YghK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x Yhh ls rt r y At Init Enter Run Flow).
- refine(YKH cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(Yar _ _ Cl(Yhh,en)C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End QRz.
Module QRA.
Import QuE Qdo.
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
Import QFa QbWX QbWZ QxN QbeF QI1 QbeH Qar Qe0 QT Qag Qci QcR QjA QZ Qap QjW QaF Qaj QaD QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QhD QvA QqA QYG Qaa QN QdC QG QkT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiZS input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ready x ->Step x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y/\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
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
}
split;[|exact(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(YKH cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(Yar _ _ C(Yi guestFn_emit_transfer_log,x)(proj1 Mx)B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma YiZT(x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(YghG pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(Yyv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YiZU input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t/\account_snapshot p t bs tx) ->
(forall site args,YN site(strlit "run_precompile")args ->YcF prologue p(fun u=>Both u/\account_snapshot p u bs tx)site(strlit "run_precompile")args) ->Both z/\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YghF as Check.
set(Tracked:=fun u=>Both u/\account_snapshot p u bs tx).
assert(Data:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte(Ix&Sx);split;[exact(YiZT x y Eq Dom Byte Ix)|].
exact(Ych p x y bs tx Sx(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y(proj2 Ix)Dom Byte(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(Yux prologue p Tracked Data YGw _ Mp _ Check p r z(reached_root _ _)(conj Init(Yjd p bs tx))Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3D f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At(Prev&Sx)Enter Body Good.
assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
destruct(YiZS input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F Before After TablesX(proj2(YiZT x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body)as(Pin&Snap).
split;[split;[|exact Pin]|].
+exact(YghC pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(Ych p x y bs tx Sx(Ych x(set_locals ls(dec_clock x))y bs tx(YdX x x(set_locals ls(dec_clock x))bs tx eq_refl(Yjd x bs tx))Snap)).
Qed.
End Prologue.
End TrackCache.
End QRA.
Module QRs.
Import QuE Qdo.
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
Import Qij QT Qag Qe5 Qf5 Qcc QZ QbD Qap QaF QaD QbG QaU QQ QdG QJ Qac Qny QhD QvA QqA QoF QN QbAF QlO QxC Qae.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Lemma paid_start_frame(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.
Lemma YiZV(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Step z/\account_snapshot en z bs tx) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot s t bs tx.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before/\account_snapshot s before bs tx).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin&Snap).
exact(conj(paid_start_frame z before S0 Pin)
(YdX s z before bs tx S0(Ych s en z bs tx(YdX s s en bs tx Entry(Yjd s bs tx))Snap))).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YtI st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
destruct(Keep en z _ Site Entry B eq_refl)as(Pin&Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Hu:Yo u hp)by(unfold Yo;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(YdX s u before bs tx Res(Ych s st u bs tx(YdX s z st bs tx Hst(Ych s en z bs tx(YdX s s en bs tx Entry(Yjd s bs tx))Snap))
(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(YKH cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H Hu Al(conj(N.le_refl _)Lim)D Byte _ Before After _ Init).
+intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_frame_exception,st)(proj1 Mst)eq_refl _ _ Hand).
4:exact(Keys _(or_intror(or_introl eq_refl))).
4:exact(Keys _(or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt"));refine(Yar _ allow _((Yi guestFn_frame_exception),st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R&Prev&Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(YdX s last t bs tx End(Ych s before last bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(Yyv cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End QRs.
Module QRB.
Import Qdo QuE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey Qhe QD4 QPB Qb6 QKp QgK QeH Qar QY QT Qag Qav QcR QaJ Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qb8 QhD QvA QN7 Qaa QaR QN Qaq QdC QG Qaz Qbv QmR QJj.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
 
Theorem YiZW buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydu cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->Yba start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiO en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiO en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Y7 t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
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
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb8 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/YiO en block tx anchor fence first key ->YcL block key \/YiO m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yqv en m _ _ _ _ _ _ Preserve K)]. }
intro Rt.
assert(Input:Ydu cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yyv cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YtZ j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YV in*;tauto. }
destruct(YiYN input ctxt s0 k ws item inner m t v lower buf address(Yss tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey(conj Rows Place)Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as((Next&Post) &Snap).
split;[|exact(Ych en m t block tx(Y1Z cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same))Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.
Theorem YiZX buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydu cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->Yba start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Y7 t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(YiZW buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To(YLg _ _ _ _ _ _ _ SR) (YLg _ _ _ _ _ _ _ RR)).
Qed.
Theorem YiZY buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydu cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->Yba start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiO en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiO en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Y7 t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(YiZW buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.
End TrackCache.
End QRB.
Module QcXo.
Import QuE Qdo.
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
Import QFa Qhe Qyf QOy QRd QPh QOz QCd QQT QI1 Qee Qb6 Qty QeH Qar QY Qgw QT Qag Qc7 QU QIo Qci QcR QjA Qan QaJ QZ QbD Qap Qbg QaF Qaj QaD QbG QQ QbS Qab Qai QAZ Qaf QAn QJ Qb8 Qac QPn QDe QRy Qny QRz QRA QRs QRB QDh QhD QvA QqA Qaa QN QkC QdC QG QNi Qae Qbf QaW Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiZZ input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_frame_start)entry ->Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Step entry ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yd8(w2n cr)(globals entry) ->YgX entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Ycv bs tx msg fence first entry recipient ->Step final/\account_snapshot entry final bs tx.
Proof.
intros D start U P R Work Front Before After Bundle Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YiZV cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(YgW entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygiw input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A)Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(YhQc input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A)Key)as Rel.
pose proof(pinned_frame cacheTag entry p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Bundle)as Initial.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiZU cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YiZR cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Before After))).
- change(YgX(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbN _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yi guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfvi input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(YiZX cacheTag buf ws X kb input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit Work Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A)Key site s args b ls rt Reach Here Enter outcome t Call Good(proj1(Rel site s args b ls rt Reach Here Enter outcome t Call Good X(proj1 Initial))))as(Pin&Snap).
split;[split;[|exact Pin]|exact Snap].
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma YiZa ws kb sel input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached YA a YfK z ->YXd z ev rec m(n2w 2) ->YiZ z(strlit "csnap"::YfI) ->Y8 z ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z ->YvB z msg ->evaluate(YfK,z)=(Some(panSem.Return v),last) ->Ydu cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot z last bs tx.
Proof.
intros D boot builder Work Front Before After U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena((Bank&_&_&Ix&_) &Bundle&Previous)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YVj z bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(YeX z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiL0 YA a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YnG z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(YeO z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At DRun Call)).
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbD _ _ _ _ At);symmetry;exact(YbD _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Id:Ym7 entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold Yf9;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydu cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiZZ entry bs pl rows n bo arr tx log buf kb ws sel msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P(Yn _ _ _ _ _ _ Site At)Work Front Before After Placed Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke))as(Fin&Snap).
assert(Dlast:memaddrs last=memaddrs final)by(now rewrite Dl,Df,De).
assert(Blast:be last=be final)by(now rewrite Bl,Bf,Be0).
assert(Older:forall q,w2n q+8<=scratchStart ->memory last q=memory final q).
{ intros;now rewrite(f_equal fst End:memory last=memory final). }
split.
- exact(Yyv cacheTag final last bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj(f_equal snd End)(conj Dlast(conj Blast Older)))Fin).
- refine(Ych z entry last bs tx _(Ych entry final last bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel final last Fin Dlast Blast Older))).
refine(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z entry hp Bundle H De Be0 _).
intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(YKH cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia.
Qed.
End TrackCache.
End QcXo.
