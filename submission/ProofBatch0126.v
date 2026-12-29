From Candidate Require Import ProofBatch0040 ProofBatch0006 ProofBatch0000 ProofBatch0056 ProofBatch0039 ProofBatch0002 ProofBatch0007 ProofBatch0012 ProofBatch0054 ProofBatch0057 ProofBatch0089 ProofBatch0085 ProofBatch0093 ProofBatch0090 ProofBatch0023 ProofBatch0055 ProofBatch0024 ProofBatch0013 ProofBatch0047 ProofBatch0046 ProofBatch0011 ProofBatch0051 ProofBatch0036 ProofBatch0034 ProofBatch0001 ProofBatch0065 ProofBatch0125 ProofBatch0041 ProofBatch0021 ProofBatch0028 ProofBatch0022 ProofBatch0038 ProofBatch0025 ProofBatch0035 ProofBatch0014 ProofBatch0003 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0018 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0053 ProofBatch0020 ProofBatch0044 ProofBatch0045 ProofBatch0026 ProofBatch0104 ProofBatch0095 ProofBatch0077 ProofBatch0120 ProofBatch0121 ProofBatch0068 ProofBatch0078 ProofBatch0067 ProofBatch0070 ProofBatch0069 ProofBatch0005 ProofBatch0114 ProofBatch0059 ProofBatch0103 ProofBatch0074 ProofBatch0076 ProofBatch0058 ProofBatch0075 ProofBatch0066 ProofBatch0116 ProofBatch0119 ProofBatch0010 ProofBatch0062 ProofBatch0063 ProofBatch0004 ProofBatch0064 ProofBatch0071 ProofBatch0061 ProofBatch0009 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0115 ProofBatch0124 ProofBatch0073 ProofBatch0105 ProofBatch0113 ProofBatch0072 ProofBatch0019 ProofBatch0080 ProofBatch0112 ProofBatch0079 ProofBatch0111 ProofBatch0088 ProofBatch0060 ProofBatch0082 ProofBatch0084 ProofBatch0081 ProofBatch0091 ProofBatch0087 ProofBatch0086 ProofBatch0083 ProofBatch0122 ProofBatch0092 ProofBatch0123 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith Lia.

Module QcSo.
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
Import Qb2 QY QU QVW QtT Qac8 QZ Qap QaH QQ Qac5 QJ Qac QcW QN Qaq QacY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Theorem YiNM {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->YB b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(Yd8F fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd8b copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(Yd9i u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)
as(_&_&Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End QcSo.

Module QcSp.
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
Import Ql7 QcM Qol QhF Qar QY Qah Qks QU Qabz QVW QacF QtT QbG Qap Qbh QaH QQ Qab Qbn Qbs QJ Qac QcSo QcW QKg Qaa QN Qaq Qas Qm1 Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiNN {F}(gate copied last:state 64 F)child bs pl rows n bo arr tx log buf msg fence first world item key stop:
let base:=Ymo world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base key stop in
mapped gate ->YH child ->YaU gate bs tx msg fence first base ->
Ydc gate child msg ->YbU gate tx world item ->Ycd gate world bs ->
reached Yfh gate Ykm copied ->Ya copied(strlit "daddr")key ->
aligned 3 key ->w2n key+24<=w2n stop ->Yd8N gate copied key stop ->
YaU copied bs tx msg fence first owns ->evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
YbU warmed tx world item/\Ycd warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)
by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YiNM copied last child tab key bs tx msg fence first owns
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto)
(or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(Yn _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp&_&Keep).
destruct Group as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Both:forall b len a,base b len ->YB b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold YB in C;lia. }
split.
- refine(Yis gate warmed tx tx world item Cache(N.le_refl _)_
(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site)_).
+exact(proj2(Yak _ _(proj1 decoder_keeps_ws)Yfh gate _ warmed(proj1 Mg)ltac:(vm_compute;reflexivity)Site)).
+intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_& (_&SlotW) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(t&_&_&_&_&E&End&_).
unfold Yj in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg gate warmed world bs lo hi(Yx item)Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcSp.

Module QcSq.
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
Import Ql7 QhF QBA Qar QT Qah QbZ Qks QacC Qau QbG Qac9 Qan QZ Qap Qaj QaH QQ Qa8 Qab Qai Qjs Qf8 Q5q Qaf Qac4 QJ QaV Qcd Qac QcSj QcSm QcSn QcSp QcW Qaa QN QiW Qas QG Qm1 Qaz QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiNO input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->
Ydc en child msg ->YfV en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start world ->YbU en tx world item ->Ycd en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU en bs tx msg fence first owns ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt false rv,ended) ->
YaU ended bs tx msg fence first owns/\YbU ended tx world item/\Ycd ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(YiNL input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate&end_&At&Ret&Exit&Hw&G&C&Pl).
change(YaU(Yl ended)bs tx msg fence first base/\
YbU(Yl ended)tx world item/\Ycd(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab&Ev&_).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YG8 gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_&Next&End)|(arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Next&End)].
- exact(YiNG start en gate end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(YiNN gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Cw&Pw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YiNK input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gp&Cp&Pp).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yah base key stop).
pose proof(Yd8m en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yn2,post)
(YP _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YiNF post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz&Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(YiNG start en arm end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+change(YaU(Yl arm)bs tx msg fence first base);rewrite E.
exact(YAL z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+change(YbU(Yl arm)tx world item);now rewrite E.
+change(Ycd(Yl arm)world bs);now rewrite E.
Qed.
End QcSq.

Module QcSr.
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
Import QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiNP {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item kb:
mapped s ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->
YgX s msg te ->YfV s msg bs ->Ydc s child msg ->
YcV s bs pl rows n bo arr tx log builder msg fence first ->
YbU s tx ws item ->Ycd s ws bs ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
YBD false s s t(ValWord child) \/
exists raised dispatch ended finish rv,
reached Yax s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydt raised rv,ended) /\
(YBD raised s finish t(ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
Yl finish=Yl ended/\
YbU dispatch tx ws item/\Ycd dispatch ws bs/\
YbF dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first/\
YaU dispatch bs tx msg fence first
(Ymo ws item bs pl rows n bo arr tx log builder fence first) /\
YcV dispatch bs pl rows n bo arr tx log builder msg fence first/\
YfV dispatch msg bs/\Ydc dispatch child msg/\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
Yan dispatch child 112 msg/\
exists depth,reached Yax s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
reached YaY depth YaI dispatch/\
Yy dispatch=Yy s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
destruct(Yd9S s t(ValWord child)(proj1 M)Run)
as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(Yn _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:YgX depth msg te)by(unfold YgX,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Ycf depth child 112 Md Record);[lia|reflexivity]).
destruct(YPf raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(Yn _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Ready&Pl).
pose proof(YiNB s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(YBY s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YiNE dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold YfV,Yj in*;now rewrite Data|split].
- unfold Ydc,Yj in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yy;now rewrite Data,G.
Qed.
End QcSr.

Module QcSs.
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
Import QaA Ql7 Qjg QhF QBA Qar QY QT QbZ Qks Qau Qan QZ Qbh Qaj QDQ QQ QaL Qa8 Qe3 Qyh Qmb Qab Qai Qbn QJ Qcd Qac QcSj Q7i QcSq QcSr QcW Qfc Qaa QN QiW Qas QG Qaz QcL.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent Yi.

Theorem YiNQ input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first in
YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start ws ->YbU s tx ws item ->Ycd s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YBD true s finish t(ValWord child)) \/
exists post,reached Yax s prepared post/\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
YaU post bs tx msg fence first owns/\YbU post tx ws item/\Ycd post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
YaU finish bs tx msg fence first owns ->
YbU finish tx ws item ->Ycd finish ws bs ->
YBD false s finish t(ValWord child) ->
exists post,reached Yax s prepared post/\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
YaU post bs tx msg fence first owns/\YbU post tx ws item/\Ycd post ws bs).
{ intros finish Domain Byte G C Pl(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(Yd5K finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h&_&_&_&_&_&_&BT&_).
refine(YiNF finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(YiNP s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb
Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &
Data&Cached&Pl&_&Own&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl(YiNE s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)
Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:Ygb dispatch(child+n2w 168)%w).
{ apply(Yt4 start s depth dispatch lower child _ M
(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(YiNO input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G&C&Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
refine(Ready finish _ _ _ _ _ Exit).
+change(memaddrs(Yl finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+change(be(Yl finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+change(YaU(Yl finish)bs tx msg fence first owns);now rewrite Data.
+change(YbU(Yl finish)tx ws item);now rewrite Data.
+change(Ycd(Yl finish)ws bs);now rewrite Data.
Qed.
End QcSs.

Module QcSt.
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
Import QaA Ql7 Qjg QhF Qch QBA Qar QjP QY QT Qks Qan QZ Qbh QDQ QaN QaL QwM Qa8 QAn QSH Qe3 Qmb Qai Qg7 Qaf QJ Qcd Qac QcSj QcSs QcW Qb7 Qfc QgH Qaa QN Qas QVa QG Qaz Qad Qbi Qae QcL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiNR input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first in
YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start ws ->YbU s tx ws item ->Ycd s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YBD true s finish t(ValWord child)) \/
exists u fin,reached Yax s Ycg u/\
evaluate(Ycg,u)=(Some(panSem.Return(ValWord child)),fin) /\Yl t=Yl fin/\
YaU u bs tx msg fence first owns/\YbU u tx ws item/\Ycd u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(YiNQ input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb
D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)
as[Fail|(post&Ready&Done&Tables&Cached&Pl)].
- now left.
- right.
destruct(YgF _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&fin&Path&Launch&_&End).
destruct(YjO _ _ _ _ _ Path _ _ End)as(z&Back&Final);rewrite Done in Back;injection Back as<-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbdY start post C Site)
as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9o input ctxt s0 k lower en D U P At ltac:(lia))
as(rec&Cur&Bottom&Room).
pose proof(YMw en post(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfH _ _ _ _ _ Path)as(last&Snap&Data).
destruct(YTO post last rec(YP _ _ C _ _ Site)Key Snap)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia. }
pose proof(YR6 _ _ _ _ _ Path _ _(reached_root prepared post))as PathU.
pose proof(YbD _ _ _ _ PathU)as Dom.
pose proof(Qbh.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+refine(YHg post u bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
*unfold Yo;now rewrite Gl.
*now rewrite Gl.
*now rewrite Gl.
+refine(YiNF post u tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
*now rewrite Gl.
*intros;apply Words;lia.
Qed.
End QcSt.

Module QcSu.
Import Qar QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QCr Qbs QSJ.

 
Theorem YiNS input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU st bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaI,dispatch))) ->
YaU last bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory last a=memory st a) /\
(forall a,YNC start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaU(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaU en bs tx msg fence first owns)by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5G en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaU before bs tx msg fence first owns)by(change(YaU(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8T input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaU(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YHb owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YRJ _ _ _ Obs))).
*exact(Yd92 input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
-- unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd8w _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd8x input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
End QcSu.

Module QcSv.
Import Qar QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QCr Qbs QAI QacS QYN QcSu.

 
Theorem YiNT input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaU ef bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory ef a=memory ex a) /\
(forall a,YNC start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaU mark bs tx msg fence first owns)by(change(YaU(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Y96 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykt dispatch msg a \/YNC start bs a).
assert(Obs:forall a,protected a ->YHb owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YRJ _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd8w _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaU result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaU(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaU m bs tx msg fence first owns)by(change(YaU(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Y96 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(YiNS input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaU(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaU lookup bs tx msg fence first owns).
{ apply(YHg result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd8V lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd7m lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (Yn8 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaU(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YRJ _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd9O input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a
D(Yn _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd8w _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.

Theorem YiNU input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YaU ef bs tx msg fence first owns/\forall a,Ykt dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(YiNT input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
End QcSv.

Module QcSw.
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
Import Qb2 Ql7 QhF Qar QT QU QSJ QYN Qan Qa8 Qai Qf8 QJ QaV Qcd QaA QcM QcSZ QcSk QcSd QcW Qaa QN Qaq Qas QG Qaz Qbt QcL QcSl QcSv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Theorem YiNV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,YnP world item b len ->owns b len) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->
reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ya9 start world ->YbU ex tx world item ->Ycd ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaU ef bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory ef a=memory ex a) /\
YbU ef tx world item/\Ycd ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo&EndTx).
destruct(YiNU input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post&Keep).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(YiNH ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(YiN4 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_&Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem YiNW input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->
reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ya9 start world ->YbU ex tx world item ->Ycd ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaU ef bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory ef a=memory ex a) /\
YbU ef tx world item/\Ycd ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo&EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A.
destruct(Yxr bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(YiNV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QcSw.

Module QcSx.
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
Import Ql7 QhF Qar QT QU QVW QacF QbG Qan Qaj QQ Qa8 Qab Qai Qf8 Qac4 QJ Qcd Qac QcSl QcW Qaa QN Qas QG QBJ Qaz QcL QcSm QcSw.
Open Scope N_scope.
Local Opaque evaluate guestAst.


 
Theorem YiNX input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
let builder:=BuilderKeyBuffer buf in
let base:=Ymo world item bs pl rows n bo arr tx log builder fence first in
let owns:=Yah base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start world ->YbU warmed tx world item ->Ycd warmed world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\
YaU post bs tx msg fence first owns/\YbU post tx world item/\Ycd post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YiNV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Call)as(End&_&Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QcSx.

Module QcSy.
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
Import Ql7 QhF QBA Qar QY QT Qah QbZ Qks QU QSJ Qnk QAN Qce Q5X Qan QZ Qap Qaj QaH QQ Qa8 Qab Qai Qjs Qf8 Qaf QJ Qcd Qac QcSl QcW QKg Qaa QN Qaq QiW Qas QG Qaz Qn4 QL8 QcL QcSn QcSw.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.


 
Theorem YiNY input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,en))) ->
YdS child ->YH child ->Yan en child 112 msg ->
Ydc en child msg ->YfV en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start world ->YbU en tx world item ->Ycd en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU en bs tx msg fence first owns ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt false rv,ended) ->
exists gate z,reached YaI en Yfh gate/\
evaluate(Yfh,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z/\
Ydc gate child msg/\YaU gate bs tx msg fence first owns/\
YbU gate tx world item/\Ycd gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _)
(proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)At Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaU ex bs tx msg fence first owns)
by(change(YaU(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbU ex tx world item)
by(change(YbU(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Ycd ex world bs)by(change(Ycd(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
destruct(YiNW input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)
as(Ge&Word&Ce&Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)
as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split.
- rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaU(Yl gate)bs tx msg fence first owns/\
YbU(Yl gate)tx world item/\Ycd(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QcSy.

Module QcSz.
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
Import Ql7 QhF QBA Qar QT Qah QbZ Qks QacC Qau QbG Qac9 Qan QZ Qap Qaj QaH QQ Qa8 Qab Qai Qjs Qf8 Q5q Qaf Qac4 QJ QaV Qcd Qac QcSj QcSm QcSn QcSp QcW Qaa QN QiW Qas QG Qm1 Qaz QcL QcSq QcSx QcSy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Theorem YiNZ input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,en))) ->
YdS child ->YH child ->Yan en child 112 msg ->
Ydc en child msg ->YfV en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start world ->YbU en tx world item ->Ycd en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU en bs tx msg fence first owns ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt false rv,ended) ->
YaU ended bs tx msg fence first owns/\YbU ended tx world item/\Ycd ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(YiNY input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate&end_&At&Ret&Exit&Hw&G&C&Pl).
change(YaU(Yl ended)bs tx msg fence first base/\
YbU(Yl ended)tx world item/\Ycd(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab&Ev&_).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaO _ _ _ _ At)as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YG8 gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_&Next&End)|(arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Next&End)].
- exact(YiNG start en gate end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(YiNN gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Cw&Pw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YiNX input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gp&Cp&Pp).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yah base key stop).
pose proof(Yd8m en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yn2,post)
(YP _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YiNF post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz&Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(YiNG start en arm end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+change(YaU(Yl arm)bs tx msg fence first base);rewrite E.
exact(YAL z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+change(YbU(Yl arm)tx world item);now rewrite E.
+change(Ycd(Yl arm)world bs);now rewrite E.
Qed.
End QcSz.

Module QcT0.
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
Import QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.

Theorem YiNa input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YaU s bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log builder fence first) ->
YjL s child ->Ycd s ws bs ->
YbU s tx ws item ->
evaluate(Ycg,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached Ycg s(Yh guestFn_frame_start)en/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycg s driver head/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
YaU head bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log builder fence first) /\
YbU head tx ws item/\Ycd head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:YcV s bs pl rows n bo arr tx log builder msg fence first).
{ exact(YAL s bs tx msg fence first owns
(YS bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W)Own). }
destruct(YdAD input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)
as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(YV6 input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ _ D)]. }
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybh en).
{ exact(YeE input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en
(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjL en child)by(change(YjL(Yl en)child);now rewrite Start).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(Yh0k en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(Yh0R s en tx ws item Start Cache)Body)as(Cached&_&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|]]]]].
change(YaU(Yl head)bs tx msg fence first owns/\
YbU(Yl head)tx ws item/\Ycd(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Ge:YaU en bs tx msg fence first owns)
by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yo en hp)by(unfold Yo;rewrite Gl;exact Hp).
split.
- destruct(YdAB en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys&Keep).
change(YaU mid bs tx msg fence first owns).
apply(YHg en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+unfold Yo;rewrite Keys by(cbn;tauto);exact He.
+lia.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a Limit;apply Keep;destruct Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
*intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Ycd en ws bs)by(change(Ycd(Yl en)ws bs);now rewrite Start).
pose proof(Yh0R s en tx ws item Start Cache)as Ce.
refine(proj2(YiNF en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End QcT0.

Module QcT1.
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
Import Ql7 QcM Qjg QhF QfJ Q8T Qar Qxs QbY Qb35 QaC Qcm Qfy QcKT QHC Qia Qcy Qaq Qas Qad Qa5.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

 



Theorem YiNb {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb address:
let s:=Yc4 head in
Yne s ->YIg head ->
(forall b len,YZ item b len ->w2n b+len<=w2n tx) ->
YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ycd s ws bs ->Ytb bs tx msg item ->
(forall b len,YZ item b len ->YU log YJ b len) ->
w2n log<=w2n tx ->
YjT s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
forall ev rec tail,YaK s ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End(prior&State&Floor)ev rec tail Chain.
assert(Before:forall w q,YaC s w q ->forall b len,YZ q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix)_))).
exact(YEF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->);exact Journal|].
split.
+intros _ w q Live p r I b len Rel.
pose proof(Yi1N head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+exists address,(w2n tx),prior;refine(conj(N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k[(_&p&r&I&Rel)|(Above&w&it&Live&Seg)]S.
*pose proof(Yi1N head b Root Fields ev rec tail Chain p r I b len Rel);lia.
*pose proof(Before w it Live b len Seg);lia.
Qed.

Theorem YiNc {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb hp oldTx oldMsg address:
let s:=Yc4 head in
Yne s ->YIg head ->
YaC old ws item ->Yo old hp ->w2n hp<=w2n tx ->
YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ycd s ws bs ->Ytb bs oldTx oldMsg item ->
(forall b len,YZ item b len ->YU log YJ b len) ->
w2n log<=w2n tx ->
YjT s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
forall ev rec tail,YaK s ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields(top&H&_&_&Low&Ready)Ptr Early Prefix Place Gaps Journal End
Live ev rec tail Chain.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof Prefix as(_&_&_&_&_&_&_& (_&_&_&_&TF&FM&_) &_).
pose proof(Yi1K old hp bs oldTx oldMsg tx msg item Gaps
(proj2(proj2(proj2(proj2 Ready))))Early ltac:(lia))as New.
refine(YiNb head bs pl rows n bo arr tx log buf msg fence first ws item kb address
Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(YkU old hp ws item Low Ready b len(or_intror Seg))as(_&_&Fit);lia.
Qed.
End QcT1.

Module QcT2.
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
Import Ql7 QcM Qjg QhF Qar QY QNG Qa8 Qcm QcW Qaq Qas Qaz Qcj QcL.
Open Scope N_scope.

Lemma YiNd {F}(head:state 64 F)world item kb bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
let s:=Yc4 head in
YaU head bs tx msg fence first
(Ymo world item bs pl rows n bo arr tx log builder fence first) ->
YbU head tx world item ->Ycd head world bs ->
sourceBase<=w2n world ->w2n kb+32<=w2n world ->Yaj bs tx ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbF s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small(Lo&Hi)Gap.
assert(Post:YaU s bs tx msg fence first(Ymo world item bs pl rows n bo arr tx log builder fence first)).
{ exact(Yd5K head s bs pl rows n bo arr tx log builder msg fence first _(fun _ _ W=>or_introl W)Group eq_refl eq_refl eq_refl). }
pose proof Post as(h&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
pose proof Cache as(_& (_&Slot) &_&Room&R).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(YO2 s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(Yis head s tx h world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold YU;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold YU;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(YtS head tx item b len(YaQ _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready&Apart).
exact(conj(YaQ _ _ _ Ready)Apart).
Qed.
End QcT2.

Module QcT3.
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
Import QbA Ql7 QhF Q8T Qar Qxs QbY QaC Qa8 Qcm Qfy Qia QcT1 QcT2 QcW Qcy Qaq Qas Qaz QcL.
Open Scope N_scope.
Import ListNotations.

Theorem YiNe {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:
let s:=Yc4 head in
Yne s ->YIg head ->
YaU head bs tx msg fence first
(Ymo world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YbU head tx world item ->Ycd head world bs ->
sourceBase<=w2n world ->Yaj bs tx ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
Ytb bs tx msg item ->
(forall b len,YZ item b len ->YU log YJ b len) ->
w2n log<=w2n tx ->
YjT s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
forall ev rec tail,YaK s ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(YiNd head world item(n2w 0)bs pl rows n bo arr tx log buf msg fence first
Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)Order Gap)as Prefix.
refine(YiNb head bs pl rows n bo arr tx log buf msg fence first world item(n2w 0)address
Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(Yda head tx item b len(proj2(proj2(proj2(proj2 Cache))))Seg)).
- exact Place.
Qed.
End QcT3.

Module QcT4.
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
Import Ql7 QhF QpV Q8T Qar QY QbY QaF QaC QaL Qa8 Qcm Qai Qeh QJ Qac Qfy QcT0 Qia QcT3 QcW Qb7 Qcy QN Qb4y Qaq Qas QG QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YiNf input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YaU s bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YjL s child ->Ycd s ws bs ->
YbU s tx ws item ->
evaluate(Ycg,s)=(Some(panSem.Return(ValWord child)),t) ->
sourceBase<=w2n ws ->Yaj bs tx ->
Ytb bs tx msg item ->
(forall b len,YZ item b len ->YU log YJ b len) ->
exists head last out,reached Ycg s driver head/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
YbU head tx ws item/\
forall address,YF4 head tx log address ->
Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(YiNa input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache Run)
as(en&mid&rv&head&last&out&Entry&Body&Driver&Drive&End&Group&Cached&Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&Before&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yew0 bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _
Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(YiNe head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia)
(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(Yc4 head)eq_refl Live)
ev rec tail Chain).
Qed.
End QcT4.

Module QcT5.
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
Import Qeb Qb1 QgG QgK QiM QbA Qb2 Qcw QbV Qbd QbR Qar Qez Qsr Qd7 Qje QnS Qau3 QauC QauB Qsd Qau4 Qhv QqK QauA Qe9 QY QT Qah QU QdV Qan Qcl Qaj QBV QQ QcB Qbc Qbb Qrr Qab Qai Qbs Qek Qaf QJ Qac QwD Qaa QN Qaq Qas QG Qaz QaQ Qad Qa5 Qbt QaW Qcj Qf7 Qae Qgg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiNg {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaZ t bs pl rows n bo arr tx log builder/\
YnX t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:Ydi(Ybq bs pl rows n log bo arr builder tx)tx bs 80)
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
assert(DirectoryKeep:forall b len,Yeo s hp directory parts records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Ync s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd4p s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Ypj s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeDh s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y2J _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yha _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeF5 s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(Yhat s t hp top directory parts parts records zones area index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.

Theorem YiNh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop)area:
let builder:=BuilderKeyBuffer buf in
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YnX t bs pl rows n bo arr tx log buf cell directory floor area/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeDW s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(YpQ s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)
as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeDn s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)
as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeBi hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeFT hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yhat s t hp top directory parts more records zones area index
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.

Theorem YiNi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YnX t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YWP s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(Yd0M en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YiNh en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yx item)addr(n2w 1)rv(fun _ _=>False)area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(YaZ(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YWP fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.

Lemma YiNj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n key)52 ->
YaZ t bs pl rows n bo arr tx log builder/\
YnX t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,Yeo s hp directory parts records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YBW s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y4r s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeBu s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeC4 s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeDk s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(Yhat s t hp hp directory parts parts records zones area item
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yda s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.

Theorem YiNk input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor area:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)s ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo0 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yva input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeDU s t(YE bs)rv Ms Sk Fit Run)
as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(YiNj s t bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(YiNj s u bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YiNi u mid bs pl rows n bo arr tx log buf cell directory floor area
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YQ _ _ _ _ Mark Mu)as Mm.
exact(YiNj mid t bs pl rows n bo arr tx log buf cell directory floor area
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.

Theorem YiNl input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n YG<=w2n bs ->w2n bs<=floor ->
YnX en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YnX last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,Yeo en hp directory parts records zones b len ->
w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(YuU en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeF3 input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top&Span&Final&Snapshot&_).
pose proof(YeF6 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjQ en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yeo en hp directory parts records zones b len ->
forall a,YB b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Ync en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)Code
(proj2 witness_preserves_index)_ _ Run). }
apply(Yhat en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QcT5.

Module QcT6.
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
Import Qb1 QaA QBA QbR Qar QY Qks QU QZ Qaj QQb QaH QaY QaN QQ Qi1 Qfk QaL QacS QmI QAn Qe3 Qmb Qbv QEg QuJ Qab Qai Qav3 Q5q Qaf QJ Qac QwD QcT5 QcW Qfc Qaa QN QG QdQ Qad Qbp Qbi Qae QrA QAW QYe Qabo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiNm {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaU s bs tx msg fence first owns ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YaU t bs tx msg fence first owns/\
YnX t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YHg s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(YiNg s t hp top bs pl rows n bo arr tx log buf cell directory floor
area M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem YiNn input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaU s bs tx msg fence first owns ->
YfV s msg bs ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\YlX after frame/\Yj after frame 112=panSem.Word msg/\
YgX after msg te/\Ydc after frame msg/\YfV after msg bs/\
YaZ after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaU after bs tx msg fence first owns/\
YnX after bs pl rows n bo arr tx log buf cell directory floor area/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YAL s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeGO input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)
as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YOx s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y0h s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))
by(apply Keys;cbn;tauto).
pose proof(YiNm s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem YiNo input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaU s bs tx msg fence first owns ->
YfV s msg bs ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\YlX after frame/\Yj after frame 112=panSem.Word msg/\
YgX after msg te/\Ydc after frame msg/\YfV after msg bs/\
YaZ after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaU after bs tx msg fence first owns/\
YnX after bs pl rows n bo arr tx log buf cell directory floor area/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YiNn input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.

Theorem YiNp {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg ptr out area:
mapped en ->Ya en(strlit "msg")msg ->Ypq en msg ->Yj en msg 24=Word ptr ->
sourceBase<=w2n ptr ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnX en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists entry mid frame hp stop,
reached Ybf en Ych entry/\evaluate(Ych,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya entry(strlit "msg")msg/\table_heap_frame en entry hp stop/\
YaZ entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf en)Run)
as(route&last&Path&Visit&_&RouteRun).
pose proof(Y4E _ _ _ _ _ Path)as Steps.
change(follows_route YoZ Yhm en YdI route)in Steps.
destruct(YQK en route YdI msg ptr Code Msg Reg Cell Steps)as(_&Arg&Read&_).
destruct(ProofBatch0056.Qabo.Yd7q route last _ msg Arg(YP _ _ Code _ _ Visit)
(Yd0T route last msg ptr _ Arg Read Low RouteRun)RouteRun)
as(entry&mid&packet&frame&_&At&Body&Frame&Message).
pose proof(Yn _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp&fp&sp&Arena&Ord&Fit).
destruct(YLG en route YdI hp fp sp Code Arena Ord Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab hp(n2w 96))in*.
assert(Hp:Yo en hp)by exact(proj1 Arena).
assert(Top:Yo entry stop)
by(change(Yo(Yl entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(YbD _ _ _ _ Full).
pose proof(QQb.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(Yl entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(YAO key(Reflected key In)en route YdI hp fp sp Code Arena Ord Steps). }
pose proof(YiNg en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area
M G C Hp Top Align Bound Dom Byte(fun a _ H=>Words a H)Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End QcT6.

Module QcT7.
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
Import QxJ QbR QjP QY Qah QU QbG QiC QQb QaY QaN QQ Qi1 QdN Qfk QmI Qbv QuJ QJ Qac QcW QaR QN Qad Qbp Qbi Qtc Qae QrA QAW QYe Qb31.
Open Scope N_scope.
Lemma YiNq:forall k,List.In k Yrn ->YdNj k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qah.entry_ok k YdNi)(functions guestAst))Yrn=true)
by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate Yi.

Theorem YiNr {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->Yj s msg 24=Word ptr ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached Ybf s YdI route/\evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya route(strlit "msg")msg/\Yj route msg 24=Word ptr/\
Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
table_heap_frame s route packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\
(forall key,List.In key Yrn ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\Y7 route bs tx msg fence first(Yah owns packet stop) /\
Yl8 route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)
as(route&last&Path&Visit&Slots&E).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQC(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(YjO _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAJ s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YLG s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YAO key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(YbD _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(YAO key(YiNq key H)s route YdI packet fp sp C Arena Ordered Steps)|].
exact(Y8K s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QcT7.

Module QcT8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM.
Local Opaque Yi guestAst evaluate.
Import QBA QaA QaL Qai.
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
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Open Scope N_scope.

Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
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
Import Qh4 QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QJ QQ Qau Qaa Qaj QaM Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar QZ Qab Qa8 QaC Qa7 Qaz QeG QN QT Qaf Qcc QgE Qic Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qb0Y Qdn Qfk QaY QQs Qh4 QJ Qaf.
Open Scope N_scope.
 
Theorem YiNs {F} mark fn body arg sites(start en:state 64 F):
YbRp mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->
exists p s m ls,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\
QJ.entry_call s fn[Var Local arg]body ls One/\en=set_locals ls(dec_clock s) /\reached p s body en.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Yf8 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRl in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc5 _ _ _ _ _ C At Marked)as Member;change(List.In p(YTH fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;pose proof Enter as Whole;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[pose proof L as L0;injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye9 v(eq_sym Sh))as(m& ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

 
Theorem YiNt {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycg x ->exists s z,clock x<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w/\reached prepared s Ycg x.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf8 _ _ _ D P QG.entry_call start x Ycg Code eq_refl eq_refl X eq_refl)
as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Edge)as T1;pose proof Edge as Ea.
apply YbMz in Mark;subst p;unfold YbMq in Edge;inversion Edge;subst.
destruct(Yf8 _ _ _ D1 P1 QG.entry_call start z YbMq Code eq_refl eq_refl At eq_refl)
as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Step)as T2;pose proof Step as Eb.
apply YbN0 in Mark;subst p.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMr in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Ye9 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf8 _ _ _ D2 P2 QG.entry_call start v YbMr Code eq_refl eq_refl R eq_refl)
as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Before)as T3;pose proof Before as Ec.
apply YbN1 in Mark;subst p;assert(Route:reached prepared s Ycg x)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_&w&W);exists w;exact(conj W Route).
Qed.

Theorem YiNu {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycg x ->
exists p s z,reached QG.entry_call start Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\
exists w,Ya z(strlit "snapshot")w/\reached prepared s Ycg x.
Proof.
intros C At.
destruct(YiNt start x C At)as(s&z&Tx&Rs&Store&Same&W).
destruct(YbN9 start s C Rs)as(x0&u&en&zz&ret&_&_&_&_&_&_&_&Ru&Prep).
destruct(Yki YbN7 YPG start u after_open_site(proj1(proj2 preparation_origins))C Ru ltac:(vm_compute;reflexivity))
as(p&Rp&Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:YPG=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.

 
Theorem YiNv {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycg x ->
exists p s o ls rt child t msg,reached QG.entry_call start Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
exists en site w lw,reached QG.entry_call start Ych en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\
List.In site[Ye1;YqY(strlit "process_message")] /\reached QG.entry_call start site w/\
Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ych en/\reached Ych en Yax p/\reached Yax p Ycg x.
Proof.
intros C At.
destruct(YiNu start x C At)as(p&s&z&Rp&Prep&Tx&Rs&Store&Same& (snap&W0&Px0)).
pose proof(ex_intro(fun w=>Ya z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached Yax p Ycg x).
{ eapply Yn;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:YPG=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(Yki YbN8 root_open start p YPG(proj2(proj2 preparation_origins))C Rp ltac:(vm_compute;reflexivity))
as(o&Ro&Edge).
assert(OP:reached root_open o Yax p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeeh o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN8 YPG=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(Ye9 v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yfs,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>
rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(YefA start o msg C Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(YiNs _ _ _ _ _ start en process_callers C Ren)as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(conj(Yn _ _ _ _ _ _ EO OP)PX))))))))).
Qed.

 
Theorem YiNw input ctxt s0 k lower bo arr pl rows n bs ws site ls msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
let s:=set_locals ls(dec_clock site)in lower<=clock s ->YkF bo arr pl rows n bs(fun c=>c=ws)site ->
Yhrk site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
Yep8 bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Cut Inv(Named&Target&Low&Journal&Buffer&Top&Floor&Tables&Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed&Root&Bad&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q&out&Mark&Out&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp&old&fresh&warm&Hp&_&_&_&_&_&MsgEnd&FirstEnd&Bs&_).
destruct(Yo0 input ctxt s0 k out _ s D Out Path)as(owner&Owner&Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as<-.
pose proof(Yva input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_&_&Ix&hp0&d&parts&records&zones&keybuf&fl&_&_&_&_&_&KeyEnd&_).
destruct Ix as(hi&journal&kb&items&row&_&_&Buf0&Align&Order&_).
change(FLOOKUP(globals site)YbA=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as<-.
destruct(YbiL start s lower M(Yae _ _ _ D)U P Here ltac:(exact Cut))
as(h&fp&sp&A&O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite(YP _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite<-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O(ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+constructor;try assumption;[split;lia].
+split;[exact Key|split;[exact Journal|split]].
*exact Tables.
*exact(Yz5 site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QcT8.

Module QYW.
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

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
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





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI Qdn QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YoZ Yhm=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yfs=true.
Proof. vm_compute;reflexivity. Qed.

Import QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yfs)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yfs)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
 
Import QcT8 Qfk Qdn QaY Qa7.
 
Definition YiNx(start x p:state 64 HostMemory.HostMemory)msg:=
exists s z o ls rt child t w lw,
reached QG.entry_call start Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\(exists v,Ya z(strlit "snapshot")v) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yy o=Yy(set_locals lw(dec_clock w)) /\
reached Ye1 w Ych(set_locals lw(dec_clock w)) /\
reached Ych(set_locals lw(dec_clock w))Yax p/\reached Yax p Ycg x/\
reached QG.entry_call start Ye1 w.
Lemma YiNy start x p msg:YiNx start x p msg ->
exists w,reached QG.entry_call start Ye1 w/\Ya w(strlit "msg")msg.
Proof.
intros(s&z&o&ls&rt&child&t&w&lw&H);exists w.
do 11(destruct H as(_&H));destruct H as(Mw&_&_&_&_&_&Rw);exact(conj Rw Mw).
Qed.
Definition Yaov(start x p:state 64 HostMemory.HostMemory)msg:=
exists s z o ls rt child t w lw sc els,
reached QG.entry_call start Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\(exists v,Ya z(strlit "snapshot")v) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yy o=Yy(set_locals lw(dec_clock w)) /\
reached(YqY(strlit "process_message"))w Ych(set_locals lw(dec_clock w)) /\
reached Ych(set_locals lw(dec_clock w))Yax p/\reached Yax p Ycg x/\
reached QG.entry_call start YcS sc/\(exists m,Ya sc(strlit "m")m) /\
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")](Yh guestFn_process_message_call)els One/\
follows_route YYr Yhm(set_locals els(dec_clock sc))(YqY(strlit "process_message"))w.
Lemma YiNz start x p msg:Yaov start x p msg ->
exists sc m,reached QG.entry_call start YcS sc/\Ya sc(strlit "m")m.
Proof.
intros(s&z&o&ls&rt&child&t&w&lw&sc&els&H);do 17(destruct H as(_&H));destruct H as(Rsc& (m&Hm) &_).
exists sc,m;exact(conj Rsc Hm).
Qed.
Theorem YiO0 input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ycg x ->
exists p s o child(t:state 64 HostMemory.HostMemory)msg,reached QG.entry_call start Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o/\Ya o(strlit "msg")msg/\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
(YiNx start x p msg \/Yaov start x p msg \/
(exists sc,reached QG.entry_call start Yhe sc/\Ya sc(strlit "m")msg/\clock p<=clock sc/\reached Yhe sc Yax p/\
forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe sc ->
lower<=clock sc ->lower<=clock t ->
forall bs pl rows n bo arr cell,YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists fence first te tab ak,Yeer p msg bs te tab ak/\w2n msg+176<=w2n tab/\w2n tab+88<=w2n ak/\
opened_child_layout p child/\YlX p child/\Yj p child 112=Word msg/\
Ydc p child msg/\Ybg p child msg/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU p tx world item/\Ycd p world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcV p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ytb bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->
YbF p world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\Yj p msg 24=Yj sc msg 24/\
(forall dir floor area,YnX sc bs pl rows n bo arr tx log buf cell dir floor area ->
exists packet stop,w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaU p bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
YnX p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first/\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,YMi sc tx log address ->YMi p tx log address) /\
(Yaw sc ->Yaw p))).
Proof.
intros D start U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(proj1 M)as C;pose proof(Yae _ _ _ D)as B.
destruct(YiNv start x C At)as(p&s&o&ls&rt&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Ent&Run&Ep&Msg&
en&site&w&lw_ol&Ren&Men&Gen&In&Rw&Mw&Een_ol&WPen_ol&EP_ol&PX_ol).
assert(Gw:Yy en=Yy w)by(rewrite Een_ol;reflexivity).
pose proof(Yn _ _ _ _ _ _ WPen_ol EP_ol)as WP.
exists p,s,o,child,t,msg;split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exact Snapshot|split;[exact Ro|split;[exact Msg|split;[exact Ep|]]]]]]].
destruct In as[<-|[<-|[]]];[left;destruct Snapshot as(z&Store&Same&Snap);exists s,z,o,ls,rt,child,t,w,lw_ol;rewrite<-Een_ol;
exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol Rw)))))))))))))))))|right].
destruct(YeF _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(YiNs _ _ _ _ _ start e route_callers C Re)as(c&sc&m&els_ol&In2&Rc&Mc&Me&Enter_ol&Ee_ol&CE).
assert(Gc:Yy e=Yy sc)by(rewrite Ee_ol;reflexivity).
destruct In2 as[<-|[<-|[]]];[right|left;destruct Snapshot as(z&Store&Same&Snap);exists s,z,o,ls,rt,child,t,w,lw_ol,sc,els_ol;rewrite<-Ee_ol,<-Een_ol;
exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol(conj Rc(conj(ex_intro _ m Mc)(conj Enter_ol Route))))))))))))))))))))].
assert(Em:m=msg).
{ pose proof(YcSL _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YP _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Me;rewrite Mw,Me in L;injection L as E0;exact(eq_sym E0). }
subst m.
assert(ScP:reached Yhe sc Yax p)
by exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Route)WP)).
exists sc;split;[exact Rc|split;[exact Mc|split;[exact(YaE _ _ _ _ ScP)|split;[exact ScP|]]]].
intros sys Rs Rsc Tc Tt bs pl rows n bo arr cell Cat Cache Lo.
pose proof(path_mapped _ _ _ _ M Rs)as Ms0.
destruct(YiNC input ctxt s0 k sys sc lower bs pl rows n bo arr cell D Rs U P Rsc Tc Cat Cache Lo)
as(msg1&fence&first&Msg1&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl0&Gap0&Gsc&Gaps&PrefixSc&Slot152).
assert(E1:msg1=msg)by(unfold Ya in Msg1,Mc;rewrite Mc in Msg1;injection Msg1 as E0;exact(eq_sym E0)).
subst msg1.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Bs:FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs))
by(pose proof Gsc as(? & ? & ? & ? &_&_&_&_&_&_&_&_&B0&_);exact B0).
change(follows_route(YoZ++[seq_first;conditional_no])Yhm e(YqY(strlit "process_message"))w)in Route.
destruct(YGz _ _ _ _ _ _ Route)as(r&mid&Steps1&Steps2).
pose proof(YP _ _ C _ _ Re)as Ce.
pose proof(f_equal fst Gc:memory e=memory sc)as MemE;pose proof(f_equal snd Gc:globals e=globals sc)as GlE.
destruct(YH7 start sc msg lower M B Rc U P Tc Mc)as(ptr&Pl&Region&Cell24).
destruct(Y8s input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(te&Tb&Tg&Mf&C8&Z152).
destruct(YczO input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(tab&ak&stop&S152&S160&WB&WLow&WGap&Old&New).
pose proof(Yd7t input ctxt s0 k sc msg lower bs D Rc U P Tc Mc Bs)as Inputs.
assert(RegE:Ypq e msg)by(exact(YZP sc e msg GlE Region)).
assert(CellE:Yj e msg 24=Word ptr)by(unfold Yj;rewrite MemE;exact Cell24).
destruct(YQK e mid r msg ptr Ce Me RegE CellE Steps1)as(Er&Mmid&_&_);subst r.
pose proof(Yeeu _ _ _ Steps2)as Ew;subst w.
destruct Region as(hp&fp&sp&Ptr&Ord&Range).
assert(PtrE:YaL e hp fp sp)by(unfold YaL in*;rewrite GlE;exact Ptr).
destruct(YLG e mid YdI hp fp sp Ce PtrE Ord Steps1)as(PtrsM&OrdM&SpanM&KeepMid).
pose proof New as New0;pose proof Old as Old0.
destruct New as(Hstop&_& (AkLo&AkHi) & (ks2&ns2&ord2&half2&_&_&EmptyAk&_)).
destruct Old as(ks&ns&ord&half&_&_&EmptyAa&_).
assert(Eh:stop=hp)by(unfold Yo in Hstop;rewrite(proj1 Ptr)in Hstop;injection Hstop as E0;exact(eq_sym E0)).
subst stop;change(w2n Yz)with scratchStart in AkHi.
pose proof(path_mapped _ _ _ _ M Rc)as Ms;pose proof(path_mapped _ _ _ _ M Re)as Me';pose proof(path_mapped _ _ _ _ M Rw)as Mm.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Ro)as Mo.
assert(Fsc:Yeer sc msg bs te tab ak)by exact(conj(conj Mf(conj Tg(conj C8 Z152)))(conj S152(conj S160(conj EmptyAa(conj EmptyAk Inputs))))).
pose proof(Yeet sc e msg bs te tab ak Fsc MemE ltac:(rewrite(proj2 Me'),(proj2 Ms);reflexivity))as Fe.
pose proof(Yees e mid msg bs te tab ak hp Fe WLow WGap AkLo ltac:(rewrite(proj2 Mm),(proj2 Me');reflexivity)KeepMid)as Fmid.
pose proof(Yeet mid en msg bs te tab ak Fmid(f_equal fst Gw)ltac:(rewrite(proj2 Mn),(proj2 Mm);reflexivity))as Fen.
pose proof(Yeet en o msg bs te tab ak Fen(f_equal fst Gen)ltac:(rewrite(proj2 Mo),(proj2 Mn);reflexivity))as Fo.
assert(U1:YD QG.entry_call start(lower+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
destruct(Yd3T input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg te Msg(proj1 Fo))as(L112&EmT&KeepT).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run Mo).
pose proof(Yees o t msg bs te tab ak hp Fo WLow WGap AkLo ltac:(rewrite(proj2 Mt),(proj2 Mo);reflexivity)ltac:(intros a Ha;apply KeepT;lia))as Ft.
assert(Fr2:table_heap_frame sc e hp hp).
{ constructor;[exact(proj1 Ptr)|unfold Yo;rewrite GlE;exact(proj1 Ptr)|exact(Yd7k start sc hp M B Rc(proj1 Ptr))|change(w2n Yz)with scratchStart;lia|
now rewrite GlE|now rewrite GlE|now rewrite(proj2 Me'),(proj2 Ms)|rewrite(YGc _ _ _ _ Re),(YGc _ _ _ _ Rc);reflexivity|intros a _;now rewrite MemE]. }
set(stop2:=Yab hp(n2w 96))in*.
assert(Fr3:table_heap_frame e mid hp stop2).
{ constructor;[exact(proj1 PtrE)|exact(proj1 PtrsM)|destruct OrdM as(_&_&_&_&_&Aln&_);exact Aln|change(w2n hp<=w2n stop2<=scratchStart);destruct OrdM as(_&HiStop&_);lia|
exact(YHs _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)|exact(YHs _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)|
now rewrite(proj2 Mm),(proj2 Me')|rewrite(YGc _ _ _ _ Rw),(YGc _ _ _ _ Re);reflexivity|exact KeepMid]. }
pose proof Fr3 as[_ HmidP AlM SpM _ _ _ _ _].
assert(GlO:globals o=globals mid)by exact(eq_trans(f_equal snd Gen:globals o=globals en)(f_equal snd Gw:globals en=globals mid)).
assert(MemO:memory o=memory mid)by exact(eq_trans(f_equal fst Gen:memory o=memory en)(f_equal fst Gw:memory en=memory mid)).
assert(Fr4:table_heap_frame mid o stop2 stop2).
{ constructor;[exact HmidP|unfold Yo;rewrite GlO;exact HmidP|exact AlM|lia|now rewrite GlO|now rewrite GlO|now rewrite(proj2 Mo),(proj2 Mm)|
rewrite(YGc _ _ _ _ Ro),(YGc _ _ _ _ Rw);reflexivity|intros a _;now rewrite MemO]. }
assert(KeysT:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply andb_true_iff in Checks as[_ Open].
exact(YbG key _(Ybx key 10)Yfs Open(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
assert(Fr5:table_heap_frame o t stop2 stop2).
{ constructor;[unfold Yo;rewrite GlO;exact HmidP|unfold Yo;rewrite KeysT by(cbn;tauto);rewrite GlO;exact HmidP|exact AlM|lia|
apply KeysT;cbn;tauto|apply KeysT;cbn;tauto|now rewrite(proj2 Mt),(proj2 Mo)|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|
intros a Ha;apply KeepT;pose proof SpM as(_&HL);change(w2n Yz)with scratchStart in HL;lia]. }
pose proof(YBY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gsc Fr2)as Ge.
pose proof(YBY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ge Fr3)as Gm.
pose proof(YBY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gm Fr4)as Go.
pose proof(YBY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Go Fr5)as Gt.
assert(Ws2:FLOOKUP(globals e)(strlit "ws")=FLOOKUP(globals sc)(strlit "ws"))by now rewrite GlE.
assert(Ws3:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))
by exact(YHs _ _ _ _ _ _ _ Ce wrapper_path_keeps_ws Steps1).
assert(Ws4:FLOOKUP(globals o)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws"))by now rewrite GlO.
assert(Ws5:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals o)(strlit "ws")).
{ exact(YbG(strlit "ws")_(Ybx(strlit "ws")10)Yfs open_keeps_ws(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
pose proof Gsc as(hp1&old1&fresh1&warm1&HpS&_&_&BT&TF&FM&MF&FH&_).
assert(hp1=hp)by(unfold Yo in HpS;rewrite(proj1 Ptr)in HpS;injection HpS as E0;exact(eq_sym E0)).
subst hp1.
assert(Tx1:w2n tx<=w2n hp)by lia.
assert(Tx2:w2n tx<=w2n stop2)by lia.
assert(TxB:w2n bs<=w2n tx)by lia.
destruct(placed_cache_frame sc e hp hp tx bs world item Fr2 Tx1 Ws2 Cached Pl0 TxB)as(C2&Pl2).
destruct(placed_cache_frame e mid hp stop2 tx bs world item Fr3 Tx1 Ws3 C2 Pl2 TxB)as(C3&Pl3).
destruct(placed_cache_frame mid o stop2 stop2 tx bs world item Fr4 Tx2 Ws4 C3 Pl3 TxB)as(C4&Pl4).
destruct(placed_cache_frame o t stop2 stop2 tx bs world item Fr5 Tx2 Ws5 C4 Pl4 TxB)as(C5&Pl5).
subst p.
assert(Fp:Yeer(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg bs te tab ak)by exact Ft.
destruct(Y1p input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt)as(Pk&Lay).
assert(Bd:forall i,i=152 \/i=160 ->w2n(Yaa(memory o)msg i)+32<=scratchStart).
{ pose proof Fo as(_& (_&G152) & (_&G160) &_);unfold Yj in G152,G160.
intros i[->| ->];unfold Yaa;[rewrite G152|rewrite G160];cbn[theWord];lia. }
pose proof Fo as(_& (_&G152) &_).
destruct(YdEn input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg tab Mf Msg G152 Bd)as(Hw&L176&_&_).
assert(LinksP:Ybg(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))child msg).
{ split;[|exact L176].
destruct Hw as(tb&_&H168&H152);unfold Yaa;unfold Yj in H168,H152;change(memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t)))with(memory t);rewrite H168,H152;reflexivity. }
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
pose proof(YiNB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(PrefixSc kb Low)Fr2 Ws2)as K2.
pose proof(YiNB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Fr3 Ws3)as K3.
pose proof(YiNB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 Fr4 Ws4)as K4.
pose proof(YiNB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 Fr5 Ws5)as K5.
exact(YxQ world item kb bs pl rows n bo arr tx log builder msg fence first t
(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)K5). }
split;[|split;[destruct S152 as(_&S152);destruct Slot152 as(_&S1);rewrite S152 in S1;injection S1 as E0;exact E0|
split;[pose proof Gsc as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T0&_);exact T0|split]]].
2:{ intros address Old1.
refine(YebJ sc t bs pl rows n bo arr tx log builder hp address
(Yn8 sc bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gsc)
(proj1 Ptr)ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity)KeepAll _ Old1).
intros key I;assert(Ks:List.In key Yrn)by(cbn in I|-*;tauto).
pose proof open_keeps_journal as Checks;rewrite List.forallb_forall in Checks.
rewrite(YbG key _(Ybx key 10)Yfs(Checks key I)(set_locals ls(dec_clock o))t _(proj1 Mo)Run).
change(FLOOKUP(globals o)key=FLOOKUP(globals sc)key);rewrite GlO,<-GlE.
exact(YAO key(YiNq key Ks)e mid YdI hp fp sp Ce PtrE Ord Steps1). }
2:{ intros Older.
pose proof Fr5 as[_ HpT _ _ _ _ _ _ _].
assert(ByteT:be t=be sc).
{ transitivity(be o);[exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
rewrite(YGc _ _ _ _ Ro),(YGc _ _ _ _ Rc);reflexivity. }
apply(YG3 t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))eq_refl eq_refl eq_refl).
refine(Y5F sc t bs pl rows n bo arr tx log builder
(Yn8 sc bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gsc)
(Yn8 t bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gt)
hp stop2(proj1 Ptr)HpT ltac:(lia)ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity)ByteT _ Older).
intros h a H0 _ Fit;unfold Yo in H0;rewrite(proj1 Ptr)in H0;injection H0 as<-;exact(KeepAll a Fit). }
intros dir floor area Scan;exists hp,stop2;split;[lia|split;[exact SpanM|]].
set(regions:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(Catalog_keys:forall key,List.In key[strlit "bal_accounts";Yag false] ->
FLOOKUP(globals mid)key=FLOOKUP(globals e)key/\FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;split.
- pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YAO key(Reflected key ltac:(cbn in I|-*;tauto))e mid YdI hp fp sp Ce PtrE Ord Steps1).
- pose proof open_keeps_catalog as Checks;rewrite List.forallb_forall in Checks.
exact(YbG key _(Ybx key 10)Yfs(Checks key I)(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
pose proof(Catalog_keys _(or_introl eq_refl))as(Am&At');pose proof(Catalog_keys _(or_intror(or_introl eq_refl)))as(Im&It).
destruct(YiNm sc e hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions
(fun _ _ O=>O)Ms Gsc Scan Fr2 ltac:(now rewrite GlE)ltac:(now rewrite GlE))as(We&Se).
pose proof(Yczv e mid bs tx msg fence first hp stop2 regions We(proj1 PtrE)HmidP AlM ltac:(lia)
(YHs _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)(YHs _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)
ltac:(now rewrite(proj2 Mm),(proj2 Me'))ltac:(rewrite(YGc _ _ _ _ Rw),(YGc _ _ _ _ Re);reflexivity)KeepMid)as Wm.
destruct(YiNm e mid hp stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions
(fun _ _ O=>O)Me' We Se Fr3 Am Im)as(_&Sm).
set(owns:=Yah regions hp stop2)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len O;now left).
destruct(YiNm mid o stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mm Wm Sm Fr4 ltac:(now rewrite GlO)ltac:(now rewrite GlO))as(Wo&So).
destruct(YiNm o t stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mo Wo So Fr5 At' It)as(Wt&St).
split;[exact Wt|].
exact(YWP t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
bs pl rows n bo arr tx log buf cell dir floor area eq_refl St).
Qed.

Theorem YiO1 input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ycg x ->
exists p s o child(t:state 64 HostMemory.HostMemory)msg,reached QG.entry_call start Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o/\Ya o(strlit "msg")msg/\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
((exists w,reached QG.entry_call start Ye1 w/\Ya w(strlit "msg")msg) \/
(exists sc m,reached QG.entry_call start YcS sc/\Ya sc(strlit "m")m) \/
(exists sc,reached QG.entry_call start Yhe sc/\Ya sc(strlit "m")msg/\clock p<=clock sc/\reached Yhe sc Yax p/\
forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe sc ->
lower<=clock sc ->lower<=clock t ->
forall bs pl rows n bo arr cell,YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists fence first te tab ak,Yeer p msg bs te tab ak/\w2n msg+176<=w2n tab/\w2n tab+88<=w2n ak/\
opened_child_layout p child/\YlX p child/\Yj p child 112=Word msg/\
Ydc p child msg/\Ybg p child msg/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU p tx world item/\Ycd p world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcV p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ytb bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->
YbF p world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\Yj p msg 24=Yj sc msg 24/\
(forall dir floor area,YnX sc bs pl rows n bo arr tx log buf cell dir floor area ->
exists packet stop,w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaU p bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
YnX p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first/\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,YMi sc tx log address ->YMi p tx log address) /\
(Yaw sc ->Yaw p))).
Proof.
intros D start U P At.
destruct(YiO0 input ctxt s0 k x lower D U P At)as(p&s&o&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Msg&Ep&Cases).
exists p,s,o,child,t,msg;do 7(split;[assumption|]).
destruct Cases as[Cre|[Ord|Sys]];[left;exact(YiNy _ _ _ _ Cre)|right;left;exact(YiNz _ _ _ _ Ord)|right;right;exact Sys].
Qed.
End QYW.

Module QcT9.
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
Import Qau Qaj Qab Q7i QcSq QiW QaA Ql7 Qjg QhF Qch QBA Qar QjP QY QT Qks Qan Qbh QDQ QaN QaL QwM Qa8 QSH Qe3 Qmb Qai Qaf QJ Qcd Qac QcW Qb7 Qfc Qaa QN Qas QG Qaz Qad Qbi Qae QcL QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QAn QcSj QZ QgN QQ Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem YiO2 input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
evaluate(Yrz,z)=(None,x) ->Yy z=Yy post ->Ya z(strlit "snapshot")snap ->
reached QG.entry_call start Ycg x ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first in
YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start ws ->YbU s tx ws item ->Ycd s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YaU x bs tx msg fence first owns/\YbU x tx ws item/\Ycd x ws bs.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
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
 
assert(Ready:YaU post bs tx msg fence first owns/\YbU post tx ws item/\Ycd post ws bs).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yy post=Yy finish ->
YaU finish bs tx msg fence first owns ->YbU finish tx ws item ->Ycd finish ws bs ->
YaU post bs tx msg fence first owns/\YbU post tx ws item/\Ycd post ws bs).
{ intros finish Domain Byte Eq G C Pl.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
split;[exact(Yd5K finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h&_&_&_&_&_&_&BT&_).
refine(YiNF finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(YaN YI preparation s)as(work&W).
destruct(YBd s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- exact(Step s eq_refl eq_refl Data(YiNE s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)Cache Place).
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
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(QZT.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Cdis&Pd).
pose proof(YiNB s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(YBY s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YiNE dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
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
destruct(YiNZ input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Done Cells Record Slot Handle Args Bs Work Cdis Pd Away Own Order Floor Ord Eval)as(Ge&Ce&Qe).
destruct(evaluate_invariants _ _ _ _ Eval)as(De&_&Be&_).
refine(Step ended _ _ _ Ge Ce Qe).
+now rewrite De,D1.
+now rewrite Be,Byte.
+rewrite Data;exact(f_equal Yy End:Yy(Yl finish)=Yy(Yl ended)). }
 
destruct Ready as(Tables&Cached&Pl).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd9o input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMw s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(Yfn(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydx;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbH _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
destruct(Ybj _ _ _ _ Store)as(_&Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia. }
split.
- refine(YHg post x bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
+unfold Yo;now rewrite Gl.
+now rewrite Gl.
+now rewrite Gl.
- refine(YiNF post x tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
+now rewrite Gl.
+intros;apply Words;lia.
Qed.
End QcT9.

Module QTN.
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
Import QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Ql7 QhF QpV Q8T Qar QY QbY QaF QaC QaL Qa8 Qcm Qai Qeh QJ Qac Qfy Qia QcT3 QcW Qcy QN Qb4y Qaq Qas QG QcL Qam Qbo QQ QgN Qb7 Qfd QcT0 QcT4.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YiO3 {F}(s y:state 64 F):code s=Yi ->evaluate(start_call,s)=(None,y) ->
exists en mid rv,child_run start_call s(Yh guestFn_frame_start)en/\Yl en=Yl s/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\Yl y=Yl mid.
Proof.
intros C Run.
destruct(Yc1 s y None _ _ Run)as(body&ls&rt&v&mid&Ent&Body&Eq&_).
pose proof Ent as(vs&_&L&_).
assert(Fn:exists ps,FLOOKUP Yi(strlit "frame_start")=Some(ps,(Yh guestFn_frame_start,One)))
by(eexists;vm_compute;reflexivity).
destruct Fn as(ps&Fn).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as E;subst body.
exists(set_locals ls(dec_clock s)),mid,v;split;[exact(called_run _ _ _ _ _ _ _ Ent)|split;[reflexivity|exact(conj Body Eq)]].
Qed.
 
Theorem YiO4 input ctxt s0 k lower s y head child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YaU s bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log builder fence first) ->
YjL s child ->Ycd s ws bs ->
YbU s tx ws item ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
YaU head bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log builder fence first) /\
YbU head tx ws item/\Ycd head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head.
set(owns:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map0 Site)as Mx.
destruct(YiO3 s y(proj1 Mx)StartRun)as(en&mid&rv&Edge&Start&Body&Back).
assert(Entry:reached Ycg s(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
rewrite Back in Head.
destruct(YV6 input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec&Frame&Cur&Floor&Gap).
pose proof Map0 as Map.
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybh en).
{ exact(YeE input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en
(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjL en child)by(change(YjL(Yl en)child);now rewrite Start).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(Yh0k en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(Yh0R s en tx ws item Start Cache)Body)as(Cached&_&Words).
change(YaU(Yl head)bs tx msg fence first owns/\
YbU(Yl head)tx ws item/\Ycd(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Ge:YaU en bs tx msg fence first owns)
by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yo en hp)by(unfold Yo;rewrite Gl;exact Hp).
split.
- destruct(YdAB en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys&Keep).
change(YaU mid bs tx msg fence first owns).
apply(YHg en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+unfold Yo;rewrite Keys by(cbn;tauto);exact He.
+lia.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a Limit;apply Keep;destruct Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
*intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Ycd en ws bs)by(change(Ycd(Yl en)ws bs);now rewrite Start).
pose proof(Yh0R s en tx ws item Start Cache)as Ce.
refine(proj2(YiNF en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.

Theorem YiO5 input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YaU s bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YjL s child ->Ycd s ws bs ->
YbU s tx ws item ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
sourceBase<=w2n ws ->Yaj bs tx ->
Ytb bs tx msg item ->
(forall b len,YZ item b len ->YU log YJ b len) ->
YaU head bs tx msg fence first(Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\
YbU head tx ws item/\Ycd head ws bs/\
forall address,YF4 head tx log address ->
Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head Base Order Gaps Journal.
destruct(YiO4 input ctxt s0 k lower s y head child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache StartRun Head)as(Group&Cached&Pl).
split;[exact Group|split;[exact Cached|split;[exact Pl|]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&Before&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yew0 bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _
Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(YiNe head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia)
(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(Yc4 head)eq_refl Live)
ev rec tail Chain).
Qed.
End QTN.

Module QND.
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
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiO6 input ctxt s0 k b sys lower bs arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YdV start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D(Yn _ _ _ _ _ _ At Site)Time U P)
as(b0&hp&world&base&bo&item&At0&_&H&_&Name&Early&Work&Cache&_&_&Place&_).
pose proof(YfG start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as<-.
rewrite B in Name;injection Name as<-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.

Lemma YiO7 {F}(s:state 64 F)bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:
YbP s bo arr pl rows n bs c ->YbP s bo0 arr0 pl0 rows0 n0 bs0 c0 ->
bs=bs0/\arr=arr0.
Proof.
intros((B&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (O&_&_&Fields) &_) &_)
((B0&_) & (idx0&h0&key0&log0&hdr0&tab0&_&_&_&_&_&_&_&_& (O0&_&_&Fields0) &_) &_).
rewrite B in B0;injection B0 as<-;rewrite O in O0;injection O0 as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&_&A).
destruct(Fields0 56 arr0(or_introl eq_refl))as(_&_&A0).
rewrite A in A0;injection A0 as<-;auto.
Qed.
End QND.

Module QcTA.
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
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN QNF QKd QLG.
Theorem YiO8 input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached body sys Yhe sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj sc msg 24=Word target/\memory sc target=memory sys target.
Proof.
intros D start Out Site U P W Time Name S CellFit.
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

pose proof(proj1 Done)as(hp1&os&fs&Ptr&_&Hi&BsFit&TxFit&_).
assert(ReadyPtr:Yo ready hp1)by exact Ptr.
destruct(Y0T sys ready sc hp1 Ms Mr ReadyPtr Hi Next Route)as(m&Nm&LowMsg&_&Keep).
pose proof(Yn _ _ _ _ _ _ At W)as Full.
destruct(YdZP _ _ _ _ body start sys sc system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvH sys parent(proj1 Ms)Self)as<-.
assert(TargetSc:Ya sc(strlit "target")target).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbE start sc msg target lower M Base Full U P Time Name TargetSc)as AddressSlot.

exists target;split;[exact Origin|split;[exact Lo|split;[exact Near|split;[exact AddressSlot|]]]].
rewrite Keep by lia;exact SeenPost.
Qed.
End QcTA.

Module QcTB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QbZ QvT Qts Qb4Y Qb4u QQ QaL Qdk Qe3 Qmb Qab QaE Qbn Qf8 QJ Qag Qaa QN Qat Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiO9 {F}(s t:state 64 F)child msg te tx:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall depth dispatch ended v,reached preparation s YaY depth ->
Yy depth=Yy s ->reached YaY depth YaI dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJI dispatch ended tx) ->
YJI s t tx/\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Keep.
destruct(YaN YI preparation s)as(k&Work).
destruct(YBd s t k(proj1 M)Run Work)
as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;split;[exact(Yeur s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(YPf false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en&last&v&Site&Init&Call&End).
assert(Data:Yy en=Yy s)
by(unfold Yy;rewrite(f_equal(@memory _ _)Init:memory en=memory depth),
(f_equal(@globals _ _)Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold Yy;now rewrite Mem,Gl)Site Init Call).
intros a A;rewrite Back,(f_equal(@memory _ _)End:memory finish=memory last),Keep.
+now rewrite(f_equal fst Data:memory en=memory s).
+unfold Qb4Y.journal_header,Yj;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yd9U depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End QcTB.

Module QcTC.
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


Import Qn1 QBS Qahk QF0 Qc1 Qv2 Qfd Qaux Qauy Qa1 Qcw.


Import Qah QazD Qw2 Qd2 QeE Qbk QfC Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QT Qaf Qaj QaB Qai QU Qaz Qad Qau Qan Qtc QaH QahE Qdw Qbx QaiE QrN Q90 QazE QaC QcN QaW QaQ QZ Qaq QY QbZ QvT Qts Qb4Y Qb4u QQ QaL Qdk Qe3 Qmb Qab QaE Qbn Qf8 QJ Qag Qaa QN Qat Qac Qayx QcF Qaz0 Qaz3 QayQ QdS Qayw Q6H QcTA QazF QcTB.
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

 
Lemma YiOA {F}(s t:state 64 F)child msg te:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
evaluate(preparation,s)=(None,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run.
destruct(YaN YI preparation s)as(k&Work).
destruct(YBd s t k(proj1 M)Run Work)
as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;now rewrite Gl. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yd9U depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.

 
Theorem YiOB input ctxt s0 k out sys sc lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached body sys Yhe sc ->lower<=clock sc ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log address,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\YMi sc tx log address.
Proof.
intros D start Out Site U P W Time S CellFit.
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

assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YebP ent post _(proj1 Mm)Call).
exact(Yebg sys mid(YP _ _(proj1 M)_ _ At)Fresh). }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YNr start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeYH start sys mid M Base FreshSite Fresh)
as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yap _ _ Fixed(_,sys)(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
assert(Cap:FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbE))).
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbE))).
rewrite(YebO ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
assert(Jr:FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YebO ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto));exact Jmid. }
pose proof(Yebs bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(YbnY mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime)as Headers.
destruct(YGZ bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(TablesR&_).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof TablesR as(hr&oldr&freshr&Ptr&A&Hi&BsFit&TxFit&_).
destruct(Y0T sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg&Name&LowMsg&_&Keep).
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbD _ _ _ _ From).
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(TsSc:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx)).
{ pose proof system_constructor_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected(strlit "ts")ltac:(cbn;tauto))Route).
pose proof TablesR as(? & ? & ? &_&_&_&_&_&_&T0&_);exact T0. }
assert(R0:exists address,YMi ready tx log address).
{ destruct(Headers 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj Zero(conj Jr(conj Cap(conj Slot(conj Count _))))))).
intros off[<-|[<-|[<-|[<-|[]]]]].
- destruct(Headers 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
- destruct(Headers 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
- destruct(Headers 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
- destruct(Headers 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
destruct R0 as(address&R0);exists tx,log,address;split;[exact JournalName|split;[exact TsSc|]].
exact(YebJ ready sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hr address TablesR Ptr Dom Keep Js R0).
Qed.
End QcTC.

Module QcTD.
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
Import Qeb Qb1 Qs7 QiM Qb2 QaB Qcw QbV Qbd Qar QnS QavC QEZ Qav8 QY QT QU Qau Qan Qcl Qaj Qa1 QaH QQ Quw Qab Qai Qbs QbL QiL QCU QJ QaV Qac Qfd QgB Qaa QN Qaq Qqd Qas QG Qaz QaQ Qbt QaW Qay Qtc QCQ QnR QAa QwD QcT5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiOC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y6J block,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
YnX t bs pl rows n bo arr tx log buf cell directory floor area/\
(forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaF else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaF]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yx r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybl s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybl s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YDW kind)=Some(ValWord(Yx r))).
{ destruct block;cbn[kind base row]in*.
- exact(YBR s "bs" bs 72(Yx r)Bs Slot).
- exact(YBR s "ts" tx 8(Yx r)Ts Slot). }
change(evaluate(YDV kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YDW kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(YWP s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yx r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a In;rewrite Width in In.
refine(Yxr bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yx r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yd0M en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(YWP last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(YiNh en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v(fun _ _=>False)area
Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition YiOD {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
YnX s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma YiOE {F}(s t:state 64 F):Yl t=Yl s ->YiOD s ->YiOD t.
Proof.
intros Frame(Group&Catalog);split.
- change(YaZ(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(YWP s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame:=YiOE.

Theorem YiOF {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->YiOD s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YiOD en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YiOD last/\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiOD t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->YiOD x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->YiOD y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YiOC x y bs pl rows count bo arr tx log buf cell directory floor area block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybq;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaD(Y6J true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(YjD _ _ _ _ Returned))as Before.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem YiOG input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->
YiOD s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->YiOD en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YiOD t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YiOF s t addr rv observe Preserve
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd7b input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- exact(YiNl input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area
nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YiOH input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
YiOD s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->YiOD en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YiOD t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site,Witness.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YiOG
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out Ygf b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yae _ _ _ D)as Base.
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(YiNg b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B)Hp Stop Al Span Domain Byte(fun a _ H=>Keep a H)Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.

Local Abbreviation YrO:= (Yh guestFn_get_code).
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem YiOI input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
YiOD s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->YiOD en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YiOD t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YiOH
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(Yn _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(YiNk input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out Full(proj1 Before)(proj2 Before)CodeRun)as Done.
pose proof(proj2(YeG9 bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full
(conj(proj1 Before)(Yhau _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ActiveAccountLookup.
End QcTD.

Module QcTE.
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
Import Qn1 QBS Qahk QF0 Qc1 Qv2 Qfd Qaux Qauy Qa1 Qcw.

Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN Q90 QlG QcTD QwD QcT5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Theorem YiOJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
Yh8 sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yla ready/\
evaluate(Yla,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\
w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeFz start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&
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
destruct(Yo0 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yva input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YQ8 true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(YhbM start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P ltac:(lia)Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeGD start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(YiOI bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit BufFit ltac:(lia)KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YiOE bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Before))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGE input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(YiOE bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(Tables&Final).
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

Theorem YiOK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
Yh8 sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yaj bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YnX wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
Yan wrapper msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YiOJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&
Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7g YF9 Yla Yhe ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YczO input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQb.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(YiNg ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(plan tx)Mr Group Catalog Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YczT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdZP _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvH sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbE start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QcTE.

Module QcTF.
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




Import Q90 QlG QcTD QwD QcT5 QaM Qn1 QBS Qahk QF0 Qc1 Qv2 Qfd Qaux Qauy Qa1 Qcw.

Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN QNF QKd QLG QcTA QcTE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

 
Theorem YiOL input ctxt s0 k out sys sc lower bs pl rows n bo arr cell plan:
Yh8 sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached body sys Yhe sc ->lower<=clock sc ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n YG<=w2n bs/\Yaj bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
w2n(YE bs)+64<=w2n arr+128/\
YaZ sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX sc bs pl rows n bo arr tx log buf cell directory floor(plan tx).
Proof.
intros SeedArea D start Out Site U P W Time S CellFit.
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
pose proof(YhbM start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P Before Fresh S Group Catalog)as Early.
assert(Observed:
(YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(YiOI bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit KeyFit ltac:(lia)KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YiOE bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Early))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(probeHp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGE input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&_).
destruct(YiOE bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(TablesR&Final).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof TablesR as(hr&oldr&freshr&Ptr&A&Hi&BsFit&TxFit&_).
destruct(Y0T sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start sc next M Base Full Hn)as Aln.
destruct(YczO input ctxt s0 k sc msg lower D Full U P Time Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQb.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(YiNg ready sc hr next bs pl rows n bo arr tx log buf cell directory floor
(plan tx)Mr TablesR Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
exists tx,log,buf,directory,floor.
split;[exact JournalName|split;[exact Buf|split;[lia|split;[unfold Yaj;lia|]]]].
split;[lia|split;[lia|split;[exact Align|split;[lia|split;[lia|exact(conj WGroup WCatalog)]]]]].
Qed.
End QcTF.

Module QcTG.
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
Import Qeb Qb1 Qs7 QaA Qb2 QaB Qcw QbV Qbd Qar QY QT QU QVW QSJ QYN Qno Qau Qan QZ Qap Qcl Qaj QQ QacS Qa8 QgD QAn QPZ Qbb Quw QEY Qav7 Qab Qac5 Qai Qf8 Qbs QbL QJ Qac QwD QcT5 QcW Qfd QgB Qaa QN Qaq Qqd Qas QG Qaz QaQ Qad Qdc Qbt QaW Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiOM {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor area:
mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(Yd8F fee,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YiNg s t hp hp bs pl rows n bo arr tx log buf cell directory floor area
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YiON {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret area:
let builder:=BuilderKeyBuffer buf in
let base:=YS bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnX s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaF]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaU t bs tx msg fence first owns/\
YnX t bs pl rows n bo arr tx log buf cell directory floor area/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdP s hp owns(old++fresh))
by(eapply YczD;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->YdP s h regular(os++fs) ->
forall item,List.In item(os++fs) ->Yav owns item).
{ intros h os fs P Bl Tr All item I.
destruct(YpQ s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaU t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd4w s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd4w s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(YiNh s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Definition YUi area(s:state 64 F):=
YaU s bs tx msg fence first owns/\
YnX s bs pl rows count bo arr tx log buf cell directory floor area.

Lemma YiOO area(s t:state 64 F):
Yl t=Yl s ->YUi area s ->YUi area t.
Proof.
intros Frame(Tables&C);split.
- change(YaU(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YWP s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.

Theorem YiOP area(s t:state 64 F)addr:
mapped s ->YUi area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->YUi area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YiOO area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))
by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YiON ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm&Final&_).
exact(YiOO area fin t Exit(conj Warm Final)).
Qed.

Theorem YiOQ area(s t:state 64 F)addr ret:
mapped s ->YUi area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YUi area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YiOO area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))
by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YiON ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm&Final&_).
exact(YiOO area fin t Exit(conj Warm Final)).
Qed.

End CatalogMessageMarks.

Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem YiOR area(s t:state 64 F)addr rv:
mapped s ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns(YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(YiOO bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(YiOP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
(YiOQ bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
s t addr rv).
Qed.

End OwnedAccountLookup.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).

Theorem YiOS input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(YiOR bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yn8 en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd8T input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YiNl input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem YiOT input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@YiOO HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(YiOS input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yn8 b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YHg b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YiNg b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.

Theorem YiOU input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t/\
(forall a,Ykt dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@YiOO HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YiOT input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yn8 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YiNk input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd9Q input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YWP post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcTG.

Module QcTH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q63 Qac7 QavG QacS QcW QaA Qb1 Qar Qez Qdf Qje QdV Qh5 QmQ Qtc Qe9 Qd7 QkI QS1 Qcj Qbb Qbd Qbs QaW Qcl Qbt Qas Qa5 Qb2 Qaq Qad Qae QaH QVW Qib QqZ Qdo QaS Qah QbR Qac QU QY QN QJ Qaf QQ QG QwD QmL QavH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiOV {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->
w2n tx<=w2n tab ->
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
YaU t bs tx msg fence first owns/\
YnX t bs pl rows n bo arr tx log buf cell directory floor(YcW area tx).
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd8H s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd8G s t child tab key M K Ev Frame Run)
as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YGk(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yap _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,YB b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(Yd8a s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeGd s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:YaZ s bs pl rows n bo arr tx log builder)
by(exact(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdP s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(YpQ s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yx r<>tab).
{ destruct(Ybl _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yx selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yx pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yx(old++fresh)++map Yx pre)
(map Yx post)(Yx selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(YeBz s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))
as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,Yeo s hp directory segments records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Ync s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfF s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yha _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads)item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Ypj s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as<-.
destruct(YpQ t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yhat s t hp top directory segments segments records zones(YcW area tx)item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QcTH.

Module QcTI.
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
Import Qb1 Qs7 QaA Qb2 QbV QBA QbR Qar QavL QY QT Qah QbZ Qks QU Qabz QVW QacF QacC Qbpe QavF QSJ QtT QZX Qnk QAN Qau Q8W Qbpf Qb4t QbG QacU Qce Qac9 Q5X Qac8 Qan QZ Qap QlI Qaj Qb4Y Qb4u Qb4a QQb QaH QQ QacS Qa8 QmF QEY Qbpn Qab Qac5 Qai Qbn Qjs Qf8 Q5q Qac4 QJ QaV Qac QcW QKg Qaa QN Qaq QiW Qas QG QBJ Qaz QaQ QavE QavD Qad Qbt Qbi QaW QavH Q63 QavG Qbpd QmL Qtc QcTG QcT5 QcTH QwD.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

 
Theorem YiOW {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 first ->Yan copied msg 152 first ->
YaU copied bs tx msg fence first owns ->
YnX copied bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->
w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
YnX warmed bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yn8 copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd8b copied last child first key bs tx msg fence first owns
(fun s=>YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(YiNg copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(YcW area tx)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(YiOM s t child fee bs pl rows n bo arr tx log buf cell directory floor
(YcW area tx)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh4t s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(Yh4t s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(YeuO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yeuo s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(YeuO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yeuo s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(YiOV s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd8H s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yeuo s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeGd s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybl s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yx q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybl s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yj s msg 152=Word(Yx w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yx q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YeuI _ _(Yx q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.

Definition YiOX {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=
exists gate ended,
reached Ywi s Yfh gate/\(forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaU gate bs tx msg fence first owns/\
evaluate(Yfh,gate)=(Ydt raised rv,ended) /\
((raised=false/\Yd8e gate ended gate false rv/\
YaZ gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX gate bs pl rows n bo arr tx log buf cell directory floor(YcW area tx))
\/exists end_arm key stop copied last,
reached Yfh gate Ykm copied/\(forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(Ykm,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaU copied bs tx msg fence first(Yah owns key stop) /\
YaZ copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX copied bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
Yan copied msg 152 first/\Ydc copied child msg/\Yd8e gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,
reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaU warmed bs tx msg fence first(Yah owns key stop) /\
YnX warmed bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem YiOY {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydc s child msg ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->Yan s msg 152 first ->
YaU s bs tx msg fence first owns ->
evaluate(Ywi,s)=(Ydt raised rv,t) ->
YiOX s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YiOX.
change(evaluate(Yd46,s)=(Ydt raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd46 s Yfh gate/\
Ya gate(strlit "msg")msg/\Yl gate=Yl s/\
evaluate(Yfh,gate)=(Ydt raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply Yd88|eapply YJy];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaZ gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaZ(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YWP s gate bs pl rows n bo arr tx log buf cell directory floor
(YcW area tx)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydc gate child msg).
{ change(Ydc(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaU gate bs tx msg fence first owns)
by(change(YaU(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YG8 gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQb.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YiNg gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKv gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(Yeum gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YiOW copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrN hp stop owns Al Room).
Qed.

Theorem YiOZ input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yah base key stop in
YUi bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\
evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YUi bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)post/\
(forall a,YB tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)
as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrN key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YiOO bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
warmed ex eq_refl Catalog)as Before.
destruct(YiOU input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done&_).
assert(TxEf:forall a0,YB tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh5C input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yhd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YiOO bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.

Theorem YiOa input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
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
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Ydt raised rv,t) ->lower<=clock t ->
exists post last YIl,
reached YaI s Ywi post/\
evaluate(Ywi,post)=(Ydt raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIl/\
YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX post bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
Yan post msg 152 first/\Ydc post child msg/\
YaU post bs tx msg fence first owns/\
(Ybz s msg ->Ybz post msg) /\
(forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycf s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YD7 raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEu s msg bs Inputs)Run)
as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
Ywi,call)=(Ydt raised rv,end_))in R.
destruct(YEw raised YaI s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (YhN(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaU ent bs tx msg fence first owns).
{ change(YaU(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycy ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxr bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YnX ent bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)).
{ exact(YWP s ent bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YiOU input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaU post bs tx msg fence first owns).
{ change(YaU(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yn8 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YWP ef post bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Frame Catalog)|].
assert(TxRecip:forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yh5C input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand(Yhd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YB tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykt s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Ybz s msg ->Ybz post msg).
{ apply Yh4w;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yak _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Ytu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem YiOb input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Ywi post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YiOX post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaU ended bs tx msg fence first base/\
YnX ended bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
YJI post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch Yfz s ->
YaU s bs tx msg fence first base ->
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),last) ->
YaU ended bs tx msg fence first base/\
YnX ended bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
YJI s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yhd9 area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaU(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YWP last ended bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh4u s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh4u s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YeuN s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YRH start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&
Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YJJ post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YiOZ input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yhd8 area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YJI done_ tail tx).
{ intros a H0.
pose proof(YAL done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh4u done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YeuN done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh4t done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YeuO done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAL tail bs tx msg fence first owns base Cover AfterTables).
+exact(YWP tail end_arm bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YJJ post gate ended tx Fit TxGate(YJJ gate copied ended tx Fit TxCopied(YJJ copied warmed ended tx Fit TxWarm
(YJJ warmed done_ ended tx Fit TxDone(YJJ done_ tail ended tx Fit TxTail(YJJ tail end_arm ended tx Fit(Yeuq tail end_arm tx Frame)K1)))))).
Qed.

Theorem YiOc input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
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
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YJI s t tx/\
YnX t bs pl rows n bo arr tx log buf cell directory floor(YcW area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(YiOa input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post&last&value&Post&Continue&Return&Message&_&New&NewCatalog&FirstPost&HandlePost&WarmPost&_&TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Post)))as Mp.
pose proof(YiOY post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YiOb input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_&BoundEnd&TxEnded).
split;[|exact BoundEnd].
refine(YJJ s post t tx _ TxRecip TxEnded).
destruct Warm as(h&_&_&_&_&_&_&_&TF&_&_&_).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QcTI.

Module QcTJ.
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
Import Qeb Qb1 Qs7 QaA Qb2 QaB Qcw QbV Qbd Qar QY QT QU QVW QYN Qno Qau Qan QZ Qap Qcl Qaj QQ QacS Qa8 QgD QAn QPZ Qbb Quw QEY Qav7 Qab Qac5 Qai Qf8 Qbs QbL QJ Qac QwD QcT5 QcW Qfd QgB Qaa QN Qaq Qqd Qas QG Qaz QaQ Qad Qdc Qbt QaW Qcj QcTG QSJ QcSv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).

 
Theorem YiOd input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t/\
(forall a,Ykt dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YUi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@YiOO HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YiOT input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yn8 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YiNk input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(YiNU input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YWP post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcTJ.

Module QcTK.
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
Import QavA QavC Qtc QSJ Qa8 QYN Qf8 Qavk QES QnS Qrr Qby Qav9 Qs7 Qqd Qfd QDG Qau QAn Qbp QbL QgB Qavj QEY Qav7 Qav8 QaA QacS QPZ Qez Qsr Qsd Qd7 QdV Qdf Qb1 Qh5 Qe9 Qaz Qcw Quw QbV Qaj Qan QcB Qai QaB Qaf Qab Qaa Qb5 Qavi Qavb Qf7 Qgg QaM Qbs Qcl Qa1 Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK Q8e Qb1 Qaz QAI Qbpc Qbpm Qb4o QgG QZ Qaq Qb4n Qb4t Qb4Y Qb4Z Qad Qavl Qavk Qavj QES Qcl Qbs Qbpn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).

 
Theorem YiOe input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YD1 HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\forall a,YB tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yh5A input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yn8 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo0 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yva input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(Yh4s code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yh5B code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yeuo code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End QcTK.

Module QcTL.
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
Import Qb1 Qs7 QaA Qb2 QbV QBA QbR Qar QavL QY QT Qah QbZ Qks QU Qabz QVW QacF QacC Qbpe QavF QSJ QtT QZX Qnk QAN Qau Q8W Qbpf Qb4t QbG QacU Qce Qac9 Q5X Qac8 Qan QZ Qap QlI Qaj Qb4Y Qb4u Qb4a QQb QaH QQ QacS Qa8 QmF QEY Qbpn Qab Qac5 Qai Qbn Qjs Qf8 Q5q Qac4 QJ QaV Qac QcW QKg Qaa QN Qaq QiW Qas QG QBJ Qaz QaQ QavE QavD Qad Qbt Qbi QaW QavH Q63 QavG Qbpd QmL Qtc QcTG QcT5 QcTH QwD QcTI QcTJ QcTK.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

 
Theorem YiOf input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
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
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Ydt raised rv,t) ->lower<=clock t ->
exists post last YIl,
reached YaI s Ywi post/\
evaluate(Ywi,post)=(Ydt raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIl/\
YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnX post bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
Yan post msg 152 first/\Ydc post child msg/\
YaU post bs tx msg fence first owns/\
(Ybz s msg ->Ybz post msg) /\
(forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycf s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YD7 raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEu s msg bs Inputs)Run)
as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
Ywi,call)=(Ydt raised rv,end_))in R.
destruct(YEw raised YaI s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (YhN(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaU ent bs tx msg fence first owns).
{ change(YaU(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycy ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxr bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YnX ent bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)).
{ exact(YWP s ent bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YiOd input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaU post bs tx msg fence first owns).
{ change(YaU(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yn8 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YWP ef post bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Frame Catalog)|].
assert(TxRecip:forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(YiOe input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand(Yhd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YB tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykt s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Ybz s msg ->Ybz post msg).
{ apply Yh4w;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yak _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Ytu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem YiOg input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yah base key stop in
YUi bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\
evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YUi bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)post/\
(forall a,YB tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)
as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrN key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YiOO bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
warmed ex eq_refl Catalog)as Before.
destruct(YiOd input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done&_).
assert(TxEf:forall a0,YB tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(YiOe input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yhd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YiOO bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcW area tx)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.

Theorem YiOh input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Ywi post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock ended ->
YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YiOX area post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaU ended bs tx msg fence first base/\
YnX ended bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
YJI post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch Yfz s ->
YaU s bs tx msg fence first base ->
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),last) ->
YaU ended bs tx msg fence first base/\
YnX ended bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) /\
YJI s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yhd9 area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaU(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YWP last ended bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh4u s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh4u s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YeuN s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YRH start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&
Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YJJ post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YiOg input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yhd8 area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YJI done_ tail tx).
{ intros a H0.
pose proof(YAL done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh4u done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YeuN done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh4t done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YeuO done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAL tail bs tx msg fence first owns base Cover AfterTables).
+exact(YWP tail end_arm bs pl rows n bo arr tx log buf cell directory floor(YcW area tx)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YJJ post gate ended tx Fit TxGate(YJJ gate copied ended tx Fit TxCopied(YJJ copied warmed ended tx Fit TxWarm
(YJJ warmed done_ ended tx Fit TxDone(YJJ done_ tail ended tx Fit TxTail(YJJ tail end_arm ended tx Fit(Yeuq tail end_arm tx Frame)K1)))))).
Qed.

Theorem YiOi input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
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
YnX s bs pl rows n bo arr tx log buf cell directory floor(YcW area tx) ->Yan s msg 152 first ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YaI,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaU t bs tx msg fence first owns/\YJI s t tx/\
YnX t bs pl rows n bo arr tx log buf cell directory floor(YcW area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(YiOf input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post&last&value&Post&Continue&Return&Message&_&New&NewCatalog&FirstPost&HandlePost&WarmPost&_&TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Post)))as Mp.
pose proof(YiOY area post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YiOh input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(TablesEnd&BoundEnd&TxEnded).
split;[exact TablesEnd|split;[|exact BoundEnd]].
refine(YJJ s post t tx _ TxRecip TxEnded).
destruct Warm as(h&_&_&_&_&_&_&_&TF&_&_&_).
pose proof(w2n_lt fence);lia.
Qed.

End HistoryHeaderArea.
End QcTL.

Module QcTM.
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
Import Qau Qaj Qab Q7i QcSq QiW Ql7 Qjg QhF Qch QBA QjP QY QT Qks Qan Qbh QDQ QaN QaL QwM Qa8 QSH Qe3 Qmb Qai Qaf QJ Qcd Qac Qb7 Qfc Qaa QN Qas QG Qad Qbi Qae QcL QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QAn QcSj QZ QgN QQ Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QbV QwD QcTG QmL QJH Qbpe Qb4Y Qb4u Qb4a QaH QcT6 Qtc QbR Qar QcW Qaz QaA QcTL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem YiOj input ctxt s0 k out sys s post z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
evaluate(Yrz,z)=(None,x) ->Yy z=Yy post ->Ya z(strlit "snapshot")snap ->
reached QG.entry_call start Ycg x ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->Yan s msg 152 first ->
Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnX s bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) ->
YaU x bs tx msg fence first owns/\
YnX x bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) /\YJI s x tx.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan.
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
 
assert(Ready:YaU post bs tx msg fence first owns/\YnX post bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) /\YJI s post tx).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yy post=Yy finish ->mapped finish ->
YaU finish bs tx msg fence first owns ->YnX finish bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) ->YJI s finish tx ->
YaU post bs tx msg fence first owns/\YnX post bs pl rows n bo arr tx log buf cell dir floor(YcW area tx) /\YJI s post tx).
{ intros finish Domain Byte Eq Mf G C Tk.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
pose proof(f_equal fst Eq:memory post=memory finish)as Em;pose proof(f_equal snd Eq:globals post=globals finish)as Eg.
pose proof G as(h&o1&f1&w1&Hp&Al&Hi&_).
assert(Fr:table_heap_frame finish post h h).
{ constructor;try assumption;try lia;try now rewrite Eg.
- unfold Yo;rewrite Eg;exact Hp.
- intros;now rewrite Em. }
destruct(YiNm finish post h h bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcW area tx)owns Cover Mf G C Fr ltac:(now rewrite Eg)ltac:(now rewrite Eg))as(Gp&Cp).
split;[exact Gp|split;[exact Cp|]].
intros a Ha;rewrite Em;exact(Tk a Ha). }
destruct(YaN YI preparation s)as(work&W).
destruct(YBd s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- exact(Step s eq_refl eq_refl Data Ms Group Scan(fun _ _=>eq_refl)).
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
destruct(YiOi area input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out(Yn _ _ _ _ _ _ Sub Site)Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Bound Slot1 Prior Saved Eval EndCut)as(Ge&Tx&Ce).
destruct(evaluate_invariants _ _ _ _ Eval)as(De&_&Be&_).
refine(Step ended _ _ _(YQ _ _ _ _ Eval Mc)Ge Ce _).
+now rewrite De,D1.
+now rewrite Be,Byte.
+rewrite Data;exact(f_equal Yy End:Yy(Yl finish)=Yy(Yl ended)).
+intros a Ha;rewrite<-Dt;apply Tx;destruct Ha as[Ha|Ha];[now left|right].
destruct Ha as(j0&tb&Ij&Gj&Ca);exists j0,tb;split;[exact Ij|split;[unfold Yj in*;now rewrite Dt|exact Ca]]. }
 
destruct Ready as(Tables&Reads&Tk).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd9o input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMw s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(Yfn(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydx;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbH _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
destruct(Ybj _ _ _ _ Store)as(_&Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia. }
assert(Mp:mapped post)by exact(YQ _ _ _ _ Prep Ms).
assert(Fr:table_heap_frame post x hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
unfold Yo;rewrite Gl;exact Hp. }
destruct(YiNm post x hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcW area tx)owns Cover Mp Tables Reads Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl))as(Gx&Cx).
split;[exact Gx|split;[exact Cx|]].
intros a Ha;rewrite<-(Tk a Ha),<-Mz;apply Keep;intro Eq.
assert(Below:w2n a<scratchStart).
{ destruct Ha as[In|Hd];[exact(proj1(Yh4u s bs tx msg fence first owns a 0 Group In ltac:(lia)))|].
pose proof(proj1(YeuN s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Hd));lia. }
subst a;rewrite Yq in Below by lia;lia.
Qed.
End QcTM.

Module QcTN.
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
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY QZ QbD QaV Qtc QaH QrN Q6H Qayz QazF QazG QazH Qfc Qbp Qks Qe3 Qac1 Qmb QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Theorem YiOk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process after last frame msg te tx log buf address fence first,
reached body sys Ych process/\reached Ych process Yax after/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
opened_child_layout after frame/\Yj after frame 112=Word msg/\YgX after msg te/\
YcV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV after msg bs/\Ydc after frame msg/\
YMi after tx log address/\w2n YG<=w2n bs/\Yaj bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(Yebv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(process&mid&frame&msg&te&wrapper&returned&before&last0&packet&tx&log&buf&directory&floor&fence&first
& (address&Fields) &_&Wr&_&ToProcess&Body&_&_&_&_&_&Time&_&Msg&Empty&Order&Front&_&_&_&_&Group&Active&Inputs&_).
pose proof(Yn _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site From))as Root.
assert(U1:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(Yebx input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Empty Group Fields Body Time)
as(after&last&Visit&RunTail&_&_&_&Layout&_&Link&Env&_&hp&Post&Fr&_&Warm).
pose proof(YBY process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(YOx process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter
(conj(Y0h process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End QcTN.

Module QcTO.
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
Import QaA QaB QT QbZ Q6H Qb0N QbF QaF Qaj Qb5M Qb4u Qiy QbI QQ QaL Qab Qai Qbn Qeh Qaf QJ QZT Qbo Qb7 Qfc Qaa QN Qb4y QG Qam Qbi Q0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiOl input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
reached Yax after Ycg s ->lower<=clock s ->YF s child ->
evaluate(Ycg,s)=(Some(panSem.Return(ValWord child)),t) ->YjL s child ->
reached Ycg s driver head ->
YcV after bs pl rows n bo arr tx log builder msg fence first ->
YMi after tx log address ->YJI after s tx ->Yeuz s log ->
YF4 head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(Yn _ _ _ _ _ _ After At)as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(Yev0 after after s bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)address(fun _ _ H=>H)
Tables(YiNA _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Fields(Yeus after tx)Keep
(YbD _ _ _ _ At)Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YV6 input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).

destruct(Yeeg _ _ _ Run)as(next&Call&Tail).
assert(Step:reached Ycg s Yu8 next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc1 next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycg s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:Ybh s)by exact(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Ms);apply(Ycf s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yevx s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.

pose proof(YWM sys actual head(YP _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ Path Rhead)(Yn _ _ _ _ _ _ Path Visit))as Same.
now rewrite<-Same.
Qed.
End QcTO.

Module QcTP.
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
Import QaA Qc5l Qch QbV QY QT Q6H Qabs QZ QaF Qaj Qb4u Qb4a QaM QaN QQ QbnL QaL Qe3 Qmb Qab Qai Qf8 Qg7 Q49 Qeh Qaf QbnM QJ Qag QcTB QcTO Qb7 Qfc QgH Qaa QN Qb4y Qaq QVa QG Qac Qdk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiOm input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yas out ->
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),last) ->
reached Yax after Ycg s ->lower<=clock s ->YF s child ->
evaluate(Ycg,s)=(Some(panSem.Return(ValWord child)),t) ->YjL s child ->
reached Ycg s driver head ->
opened_child_layout after child ->Yj after child 112=Word msg ->YgX after msg te ->
YcV after bs pl rows n bo arr tx log builder msg fence first ->
YMi after tx log address ->
(forall depth dispatch ended v,reached preparation after YaY depth ->
Yy depth=Yy after ->reached YaY depth YaI dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJI dispatch ended tx) ->
YF4 head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YhXH after head(proj1 Ma)(Yn _ _ _ _ _ _ At Visit))as(q&Hit).
destruct(Yh0p after q(proj1 Ma)Hit)as(post&Prep).
assert(Ready:reached Yax after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite Y6c,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(YgF _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u&fin&Path&Launch&_&End).
pose proof(Yh0n sys u s(YP _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ After Launch)(Yn _ _ _ _ _ _ After At))as Same;subst u.
pose proof(Yn _ _ _ _ _ _ Root(Yqm after))as Here.
destruct(Yd9o input ctxt s0 k lower after D U Saved Here
(N.le_trans _ _ _ Time(YaE _ _ _ _ At)))as(rec&Cur&Bottom&Room).
pose proof(YMw after post(proj1 Ma)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfH _ _ _ _ _ Path)as(z&Snap&Data).
destruct(YTO post z rec(YP _ _(proj1 Ma)_ _ Ready)Key Snap)as(G&Words).
injection Data as Mt Gt.
destruct(YiO9 after post child msg te tx Ma Layout Link Empty Prep Keep)as(K&J).
refine(YiOl input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address
D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite<-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
unfold YB in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(YeuN after bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)a(fun _ _ O=>O)Tables Header)). }
intro Eq;subst a;rewrite Yq in L by lia;lia.
- pose proof(Yn _ _ _ _ _ _ To After)as A.
destruct(YRI start out s after _ _(proj1 M)Out(Yn _ _ _ _ _ _ A At)A)as(EJ&EC).
destruct Fields as(_&_&Zero&Name&Cap&_).
unfold Yeuz;rewrite EJ,EC;split;[rewrite<-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End QcTP.

Module QcTQ.
Import QwD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbZ QvT Qts Qb4Y Qb4u QQ QaL Qdk Qe3 Qmb Qab QaE Qbn Qf8 QJ Qag Qaa Qat Qac Qas QQb QfT QmQ QdV Qj5 Qje Qa5 Qaq QbR Qad Qaf QN QY QlG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiOn {F}(s t:state 64 F)dir ceiling:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall hp,Yo s hp ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YdQ s dir ceiling ->YdQ t dir ceiling.
Proof.
intros M D B G Ac Ix Frame(hp&parts&records&zones&Dir&Pieces&Idx&Lists).
pose proof(proj1 Dir)as H.
assert(Top:Yo t hp)by(unfold Yo;now rewrite G).
assert(Keep:forall b len,Yeo s hp dir parts records zones b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len P a(L&R);destruct(Ync _ _ _ _ _ _ Dir b len P)as(_&_&End).
apply(Frame hp H);lia. }
exists hp,parts,records,zones;split.
- exact(Ypj s t hp hp dir parts parts records zones Dir M D B Top
(N.le_refl _)(or_introl eq_refl)Ac Keep).
- split.
+intros b len P;exact(Pieces b len(Ywn s t hp hp dir parts parts records zones Dir Keep b len P)).
+split;[|exact(Yhar s t hp dir parts records zones ceiling Lists Keep)].
intros item Name(Lo&Width&Wide&Content)b len P;rewrite Ix in Name.
refine(Idx item Name(conj Lo(conj Width(conj Wide _)))b len P).
refine(YfF t s hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros x n a S(L&R);destruct(Yha _ _ _ _ _ _ Content Lo Wide x n S)as(_&_&End).
symmetry;apply(Frame hp H);lia.
Qed.

Lemma YiOo {F}(s t:state 64 F)child msg te area:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YdQ s dir area) ->
(forall depth dispatch ended v,reached preparation s YaY depth ->
Yy depth=Yy s ->reached YaY depth YaI dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->
forall dir,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord dir) ->YdQ ended dir area) ->
forall dir,FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->YdQ t dir area.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Seed Keep dir Account.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YaN YI preparation s)as(k&Work).
destruct(YBd s t k(proj1 M)Run Work)
as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;rewrite Gl in Account.
exact(YiOn s t dir _ M D B ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl) (fun _ _ a _=>f_equal(fun m=>m a)Mem)(Seed dir Account)). }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPf false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en&last&v&Site&Init&Call&End).
specialize(Keep depth en last v At ltac:(unfold Yy;now rewrite Mem,Gl)Site Init Call).
pose proof(path_mapped _ _ _ _ Md Site)as Me.
pose proof(YQ _ _ _ _ Call Me)as Ml.
assert(G:globals t=globals last)by(rewrite Names;exact(f_equal(@globals _ _)End)).
rewrite G in Account.
refine(YiOn last t dir _ Ml _ _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)_(Keep dir Account)).
- rewrite D.
exact(eq_trans(proj2 M) (eq_sym(proj2 Ml))).
- destruct(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
rewrite B,Byte,(f_equal(@be _ _)Init:be en=be depth).
symmetry;exact(QQb.reached_byte_order _ _ _ _ At).
- intros hp H a L0;rewrite Back;exact(f_equal(fun x=>memory x a)End).
Qed.
End QcTQ.

Module QcTR.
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
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN QcTE QfT QavU QlG QwD QcT6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Theorem YiOp input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:
Yh8 sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Ych process ->
FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->
YdQ process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YiOK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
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
destruct(YiNp wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet(plan owner)Mw Message Region Field Lo G
(YWP call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)
as(en&mid&frame&hp&top&Seen&_&_&_&Tables&Scan).
assert(en=process)by exact(YeH0 sys en process(proj1(path_mapped _ _ _ _ M At))
(Yn _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct Tables as(_&_&_&_&_&_&_&_&_&T&_).
rewrite Ts in T;injection T as<-.
destruct Scan as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as<-.
exists h,parts,records,zones;auto.
Qed.
End QcTR.

Module QcTS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbV QBA QbR Qar QY QT Qks Qcc Qau QbG QZ QlI Qaj Qb4u QQb QaH QQ QaL Qdk Qyh Qaut QEY Qab Qai Qf8 Qav4 Qaf QbnM QJ QaV Qac Qag QcTI Qfc Qaa QN QiW QG Qav0 Qad Qbp Qbi QVA QcTR QfT QlG Qtc QwD QcT6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Theorem YiOq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:
Yh8 sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->
YdQ x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(YeGI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ych process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof C as(_&_&_&_& (_&Account&_) &_).
pose proof(YiOp input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea
D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)Lim)as Tight.
destruct(YiNo input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(plan tx)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs Tight Process Time)
as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YMV sys x after(YP _ _(proj1 Mo)_ _ Site)).
- exact(Yn _ _ _ _ _ _ X(Yqm x)).
- exact(Yn _ _ _ _ _ _ AtTail(Yqm after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
destruct Ca as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as<-.
exists h,parts,records,zones;auto.
Qed.
End QcTS.

Module QcTT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbV QBA QbR Qar QY QT Qks Qcc Qau QbG QZ QlI Qaj Qb4u QQb QaH QQ QaL Qdk Qyh Qaut QEY Qab Qai Qf8 Qav4 Qaf QbnM QJ QaV Qac Qag QcTI Qfc Qaa QN QiW QG Qav0 Qad Qbp Qbi QVA QcTS QlG QfT Qtc QwD QcTG QcT6 QmL Qdf.
Open Scope N_scope.

Lemma YiOr {F}(s:state 64 F)bo arr pl rows n bs cell:
YbP s bo arr pl rows n bs cell ->
Yh8 s(YcW(fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(YhbL s bo arr pl rows n bs cell S hp dir H A)as(h&ps&rs&zs&D&B&I&Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(YDM s(YPm hp) (YcW(fun _ _=>True)hp)ad _ _
(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.

Lemma YiOs {F}(s:state 64 F)dir tx area:
YdQ s dir(YcW area tx) ->YyI s dir(w2n tx).
Proof.
intros(h&ps&rs&zs&D&B&I&_);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Theorem YiOt input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:
Yh8 sys(YcW area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x YaY depth ->Yy depth=Yy x ->
reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->
evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJI dispatch ended transaction/\
(forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->
YdQ ended directory(YcW area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(YeGI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first
&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty
&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ych process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(YeGQ input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YMV sys x after(YP _ _(proj1 Mo)_ _ Site)).
- exact(Yn _ _ _ _ _ _ X(Yqm x)).
- exact(Yn _ _ _ _ _ _ AtTail(Yqm after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
pose proof Ca as(_&_&_&_& (_&Ac&_) &_).
pose proof(YiOq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory(YcW area)SeedArea
D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _
(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca)Lim)as Tight.
pose proof(Yqm after)as Prep.
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaO _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaO _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.

pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Ygb dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaO _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yt4 start after depth dispatch lower child _ M
(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))
ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Ytu child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.

pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
pose proof Wa as(hp0&old&fresh&warm&Ptr&Ali&Hi&_).
assert(Top:Yo depth hp0)by(unfold Yo;now rewrite Globals).
pose proof(YbD _ _ _ _ Depth)as Domain.
pose proof(QQb.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(YiNm after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor
msg fence first(YcW area tx)owns Cover Ma Wa Tight Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yag false))Globals))as Kept.
destruct(YiOO bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(YcW area tx)depth dispatch DispatchFrame Kept)as(WarmE&Bound).
assert(Ready:YfV dispatch msg bs).
{ change(YfV(Yl dispatch)msg bs);rewrite DispatchFrame;change(YfV depth msg bs).
unfold YfV,Yj in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:Ydc dispatch child msg).
{ change(Ydc(Yl dispatch)child msg);rewrite DispatchFrame;change(Ydc depth child msg).
unfold Ydc,Yj in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:Yan dispatch msg 152 first).
{ change(Yan(Yl dispatch)msg 152 first);rewrite DispatchFrame.
change(Yan depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold Yj in F'|-*;now rewrite Mem]. }
destruct(YiOc area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)De Dl Ready WarmHandle SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep&h&endParts&endRecords&endZones&Dir&_&_&_&_&_&Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as<-.
exists h,endParts,endRecords,endZones;auto.
Qed.

Theorem YiOu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x YaY depth ->Yy depth=Yy x ->
reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->
evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJI dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(YiOt input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v
_(YiOr sys bo arr pl rows n bs cell S)D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End QcTT.

Module QcTU.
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
Import QaA QbV QBA Qar QY QT Qks QU Qcc QcN Q8E Q5r Qan QZ QaH QaL Qa8 QmF Qe3 Qmb Qai QazH Qaf QbnM QJ Qfc Qaa QN QG Qad Qbp QVA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YiOv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x post child m te0 transaction lg buffer edge top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax x ->
opened_child_layout x child ->Yj x child 112=Word m ->YgX x m te0 ->
YfV x m bs ->Ydc x child m ->
YcV x bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)m edge top ->
Yaj bs transaction ->w2n YG<=w2n bs ->
evaluate(preparation,x)=(None,post) ->
Ya x(strlit "msg")m/\Ybz post m.
Proof.
intros D start Out Site U P Cut Run S CellFit Hit Lay MsgSlot Empty Inputs Handle Group Order Floor Prep.
destruct(Yeds input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process&mid&frame&msg&te&wrapper&tx&log&buf&address&fence&first&ak&hpP&
Wr&Pr&Body&Time&Msg&Env&Active&W&Fields&S152&S160&E1&E2&Hp&L1&L2&L3).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Wr Pr)))as Root.
assert(U1:YD QG.entry_call start(lower+1))by(intros p x0 f args b ls sh Pairs At Call Ent Enough;exact(U p x0 f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x0 sp fp A B;exact(P tag x0 sp fp A ltac:(lia))).
destruct(Yebx input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Env Active Fields Body Time)
as(after&last&Visit&RunTail&_& (rec&Cur&Rs&Rd) & (_&Name) &Layout&_&Link&_&_&hp&Post&Fr&_&_).
pose proof(YBY process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp W Fr)as ActiveAfter.
destruct Fr as[Hb Ha _ _ _ _ Dom _ Keep].
assert(Eh:hp=hpP)by(unfold Yo in*;rewrite Hp in Hb;injection Hb as E0;exact(eq_sym E0));subst hp.
assert(Slot:forall off t,off+8<=176 ->Yan process msg off t ->Yan after msg off t).
{ intros off t Lo0(Dm&Cm);split;[rewrite Dom;exact Dm|unfold Yj in*;rewrite Keep;[exact Cm|]].
rewrite Yq by(pose proof(w2n_lt hpP);lia);lia. }
assert(Root0:forall t,w2n t+88<=w2n hpP ->Yd6 process t ->Yd6 after t).
{ intros t Fit0 E0;unfold Yd6,Yj in*;rewrite Keep;[exact E0|].
rewrite Yq by(pose proof(w2n_lt hpP);lia);lia. }
pose proof(Yn _ _ _ _ _ _ Out Site)as Sys.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(x=after).
{ apply(YMV sys x after C).
- exact(Yn _ _ _ _ _ _ Hit(Yqm x)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Wr(Yn _ _ _ _ _ _ Pr Visit))(Yqm after)). }
subst x.
pose proof(proj1(proj2 Lay))as E;rewrite(proj1(proj2 Layout))in E;injection E as<-.
rewrite Link in MsgSlot;injection MsgSlot as<-.
split;[exact Name|].
pose proof(proj2(Slot 152 first ltac:(lia)S152))as Wa.
pose proof(proj2(Slot 160 ak ltac:(lia)S160))as Wz.
destruct(Yeec after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top first Group Wa(Root0 first ltac:(lia)E1))
as(h1&a&H1&Ta&A&Small).
destruct(Yeed after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top ak Group Wz(Root0 ak ltac:(lia)E2))
as(h2&z&H2&Tz&Z).
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
destruct(Yeee 152(or_introl eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h1 a D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Ta ltac:(rewrite A;exact Wa)H1(fun _=>Small)Prep)
as(_&_&_&_&_&_&_&KeepA&_).
destruct(Yeee 160(or_intror eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h2 z D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Tz ltac:(rewrite Z;exact Wz)H2 ltac:(intros F;discriminate F)Prep)
as(_&_&_&_&_&_&_&KeepZ&_).
change(w2n msg+176<=w2n(theWord(Yj post msg 152)) /\w2n(theWord(Yj post msg 152))+88<=w2n(theWord(Yj post msg 160))).
rewrite KeepA,KeepZ,A,Z;exact(conj L1 L2).
Qed.
End QcTU.

Module QcTV.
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
Import QaB QbZ Q6H Qb0N QbF Qaj Qb5M Qiy QbI QQ Qab Qbn QZT Qbo Qam Qbi Q0f QaA Qc5l QbV QBA Qar QY QT Qah Qks Qcc QMK Q5r Qan QaF Qb4u QcTN QbnL QaL Qa8 Qe3 Qmb Qai Qf8 Q49 Qeh Qaf QbnM QJ QaV Qag QcTP Qb7 Qfc Qaa QN Qb4y QG QVA Qac Qdk QZ Qg7 QcTQ QcTS QcTT QfT Qb5L QbR Qae Qad QcTU QmF QU QlG QmL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key(strlit "ts")YeZ6 Yax=true.
Proof. vm_compute;reflexivity. Qed.

Local Example catalog_start_keys:
Yevt(strlit "bal_accounts")=true/\ Yevt(Yag false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YiOw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log dir area:
Yh8 sys(YcW area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
(forall hp,Yo launch hp ->w2n hp<=scratchStart) ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
YdQ head dir(YcW area tx) /\
(forall m,Ya after(strlit "msg")m ->Ybz head m).
Proof.
intros SeedArea D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Cap Account.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ M _ _ Sys)as C.
pose proof(YP _ _ C _ _ Tail)as A.
destruct(YiOk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process&other&last&frame&msg&te&tx0&log0&buf&address&fence&first&En&Child&Ret&
Layout&Link&Empty&Tables&Inputs&Handle&Fields&OldFloor&Order).
assert(other=after).
{ apply(YMV sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(Yqm other)).
- exact(Yn _ _ _ _ _ _ Tail(Yqm after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec&Cur&Gap).
destruct(Yedt after last _ rec A Cur Ret)as[(r&failed&Fail)|(post&u&z&Prep&Launch&Body&Words&Gl&Dom&Byte)].
{ destruct(YhXH after head A(Yn _ _ _ _ _ _ At Head))as(q&Hit).
destruct(Yh0p after q A Hit)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yh0n sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as FrameEq _;subst frame.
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
assert(Map:mapped start)by exact(conj M(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys Tail)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ma.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(path_mapped _ _ _ _ Map Entry)as Ms.
destruct(YV6 input ctxt s0 k lower launch child D U1 P1 Entry Time Active)as(r&Fr&Cr&Floor&Bound).
pose proof(YMw after post A Prep(strlit "cur_cont")(or_intror eq_refl))as K.
rewrite Gl,K,Cur in Cr;injection Cr as<-.
assert(Lim:forall d,FLOOKUP(globals post)(strlit "bal_accounts")=Some(ValWord d) ->YdQ post d(YcW area tx)).
{ refine(YiOo after post child msg te(YcW area tx)Ma Layout Link Empty Prep _ _).
- intros d Name;exact(YiOq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx d(YcW area)SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Name).
- intros depth dispatch ended v Depth Data Hit SameFrame Eval.
exact(proj2(YiOt input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx depth dispatch ended v area SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Depth Data Hit SameFrame Eval)). }
assert(Ready:forall d,FLOOKUP(globals launch)(strlit "bal_accounts")=Some(ValWord d) ->YdQ launch d(YcW area tx)).
{ intros d Name;rewrite Gl in Name.
refine(YiOn post launch d _(YQ _ _ _ _ Prep Ma)Dom Byte
ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl)_(Lim d Name)).
intros hp H a L;assert(Hi:w2n hp<=scratchStart)by(apply Cap;unfold Yo;now rewrite Gl).
apply Words;intro E;subst a;rewrite Yq in L by(pose proof(w2n_lt child);lia);lia. }
destruct(Yeeg _ _ _ Call)as(next&Start&Rest).
assert(Step:reached Ycg launch Yu8 next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Start]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next launched _ eq_refl Rest)as(back&Drive&ReturnLast).
destruct(Yc1 next back None _ _ Drive)as(q&ds&rt&retvalue&drvlast&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd Look)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycg launch driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(EmptyL:Ybh launch)by exact(YeE input ctxt s0 k _ _ launch(strlit "evm_empty")D Entry ltac:(cbn;auto)).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Ms);apply(Ycf launch child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
assert(Eq:head=actual).
{ exact(YWM sys head actual C(Yn _ _ _ _ _ _ Site Head)(Yn _ _ _ _ _ _ Site Rhead)). }
subst head.
assert(CurL:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl,K,Cur.
destruct(Yeef launch next child rec Ms Active CurL Floor Bound Cells EmptyL(or_introl Quiet)Start)as(Low&Heap&_&Domain&OrderB).
pose proof(Yevv launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj1 catalog_start_keys)Start)as Ac.
pose proof(Yevv launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj2 catalog_start_keys)Start)as Ix.
change(FLOOKUP(globals next)(strlit "bal_accounts")=Some(ValWord dir))in Account;rewrite Ac in Account.
split.
{ refine(YiOn launch actual dir _ Ms Domain OrderB Heap Ac Ix _(Ready dir Account)).
intros hp H a L;apply Low;specialize(Cap hp H);lia. }
intros m LocalMsg.
destruct(YiOv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after post child msg te _ _ buf fence first
D Out To U P Cut Run Prior Cell Tail Layout Link Empty Inputs Handle Tables Order OldFloor Prep)as(Name&Warm).
unfold Ya in Name,LocalMsg;rewrite Name in LocalMsg;injection LocalMsg as<-.
destruct Tables as(hp&os&fs&warms&_&_&Hi&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Hi.
refine(Yrj post actual msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros a[_ End];change(memory next a=memory post a).
rewrite Low by lia;apply Words;intro E;subst a.
rewrite Yq in End by(pose proof(w2n_lt child);lia);lia.
Qed.
End QcTV.

Module QcTW.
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
Import QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Ql7 QhF QpV Q8T QY QbY QaF QaC QaL Qa8 Qcm Qai Qeh QJ Qac Qfy Qia QcT3 Qcy QN Qb4y Qaq Qas QG QcL Qam Qbo QQ QgN Qb7 Qfd QcT0 QcT4 QbV QwD QcTG QmL QJH Qbpe Qb4Y Qb4u Qb4a QaH QcT6 Qtc Qar QcW Qaz QaA QcTL QbR QbZ Qb0N QbF Qiy QbI Qbn Qb5L Qbp QcTV QTN QcTM.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Lemma YiOx input ctxt s0 k lower s y head child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YjL s child ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YV6 input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Fr&Cur&Floor&Bound).
assert(Empty:Ybh s)by exact(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Ms);apply(Ycf s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yeef s y child rec Ms Active Cur Floor Bound Cells Empty(or_introl Quiet)StartRun)as(Low&Heap&Tables&Domain&Byte).
intros a L;change(memory(Yl head)a=memory s a);rewrite Head;exact(Low a L).
Qed.

 
Theorem YiOy input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YjL s child ->
evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
YnX s bs pl rows n bo arr tx log buf cell dir floor area ->
YaU head bs tx msg fence first owns/\
YnX head bs pl rows n bo arr tx log buf cell dir floor area/\
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head Cover Own Scan.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YV6 input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Fr&Cur&Floor&Bound).
assert(Empty:Ybh s)by exact(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Ms);apply(Ycf s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yeef s y child rec Ms Active Cur Floor Bound Cells Empty(or_introl Quiet)StartRun)as(Low&Heap&Tables&Domain&Byte).
pose proof(Yevv s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun:FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))as Ac.
pose proof(Yevv s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun:FLOOKUP(globals y)(Yag false)=FLOOKUP(globals s)(Yag false))as Ix.
assert(BsKey:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by exact(Yevv s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun).
assert(TsKey:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by exact(Yevv s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Fy:table_heap_frame s y hp hp).
{ constructor;try assumption;try lia.
- unfold Yo in*;now rewrite Heap.
- intros a L;apply Low;change(w2n hp<=scratchStart)in Hi;lia. }
destruct(YiNm s y hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
area owns Cover Ms Own Scan Fy Ac Ix)as(Gy&Cy).
split;[change(YaU(Yl head)bs tx msg fence first owns);rewrite Head;exact Gy|].
split;[exact(YWP y head bs pl rows n bo arr tx log buf cell dir floor area Head Cy)|].
intros a L;change(memory(Yl head)a=memory s a);rewrite Head;exact(Low a L).
Qed.
End QcTW.

Module QcTX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb93 Qb94 Qb0I Qb92 Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI Qb96 Qb98 Qb97 Qb0J Qb95 QOQ Qan8 QaB Qhw Qah Qm6 Qb99 Qly Q1O QawN.
Local Opaque Yi guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.






 


 


 


Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yedm x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 


End RecordRead3.
End QcTX.

Module QcTY.
Import panProps.
Import Qdn QY QaM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QpM QaRV QahY QqF QpH Qq2 Qjb QcB Qh8 Qan Qac QeG Qa7 Qa8 Qaz Qah QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YcbI.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import SourceSemantics.
Import QaNS QiB Qpy Qbx Qai QbH QF0 Qaj Qau.
Lemma YiOz {F}(start owner:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body owner ->Ya owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(YcRP start owner cell(proj1 M)Owned Target)as(name&Member&Bind).
destruct(YcbJ start owner(proj1 M)Owned)
as(entry&final&ret&last&At&Run&Frame&OwnerPath&Code&Prefix).
destruct(YdaE start entry final name ret Member M Base At Run)
as(ptr&nib&Name&Nib&Al&Nlo&Sp).
assert(Key:keeps_key name YDY YCJ=true).
{ destruct sys_heap_checks as(_&_&_&_&Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
symmetry;exact(proj2(Yak _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal(@globals 64 F)Frame).
rewrite<-GlobalEq,OwnerKey,Bind in Name;injection Name as<-.
exact Al.
Qed.




Import QcTX Qxw.
End QcTY.

Module QBg.
Import QlS.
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
Import QaA Qbo3 Qbd Qxb QeG Qar QY QT QU Qbnr QbG Qan QZ QfH Qb35 Qbo9 QboB Qbnl Qd5 QLb Qaro QOA Qai Qbs QJ Qac Qb9 QBh QeH Qjz Qaa QGO QV4 QaI QaR QN Qaq Qas QG Qvo Qkj Qad Qa5 Qbt Qcj.
Open Scope N_scope.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque evaluate Yi guestAst.

 
Definition YiP0 {F}(s:state 64 F)bs(tx:word 64)(X:word 64->N->Prop) :=
forall h r,Ybe s h r ->Yj s bs 72=panSem.Word(Yx r) ->
forall b len,YZ r b len ->w2n b<w2n tx ->X b len.

Definition mark_step {F}(s t:state 64 F)bs tx:=
forall X,YiP0 s bs tx X ->YiP0 t bs tx X.

Lemma YLB {F}(s t:state 64 F)bs tx:
Yl t=Yl s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 _)E).
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
- refine(Yly t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl
(eq_sym(f_equal(@memaddrs 64 _)E)) (eq_sym(f_equal(@be 64 _)E))_).
intros;now rewrite Mem.
- unfold Yj in*;now rewrite Mem in Slot.
Qed.

Lemma YiP1 {F}(s:state 64 F)(hp:word 64)top r q b k:
Ybe s top q ->Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
YZ q b k ->YZ r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
destruct Shape as(pos&next&live&slots& ((F0&N0&O0) &K0&K1&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.

Lemma YiP2 {F}(s t:state 64 F)bs tx h top r q:
Ybe s h r ->Yj s bs 72=panSem.Word(Yx r) ->
Ybe t top q ->Yj t bs 72=panSem.Word(Yx q) ->
w2n tx<=w2n h ->Yx q=Yx r ->
(q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(Ya7 t top hp q u Q Ru Same).
subst u;destruct(YiP1 t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.

Theorem YiP3 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X en dir packet) ->
Ydm en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
Yby en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
(forall h,Yo en h ->w2n bo+72<=w2n h) ->
(forall addr,Ya en(strlit "addr")addr ->Yni en tx addr) ->
YVd start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YUE en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YET bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybl en bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yx q))in Field.
assert(q=r)by(apply(Ya7 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YRo true)g ->Ya g(strlit "addr")addr ->Tables g ->Yby g msg ->Yni g tx addr ->evaluate(YRo true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh1V input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(Yn _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhF true)pre ->Tables pre ->Yo pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\YDR pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yjr pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&NewLive&C&Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb)C)))). }
destruct(Yh1t input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret
D Sys At U Pair Ret RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites
ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)
as(h&q&P&_&_&Eq&Loc&Final&_).
exact(YiP2 en t bs tx hp h r q(YaQ en hp r Ready) (proj2 Bind)
(proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final)))ltac:(lia)Eq Loc).
Qed.

Lemma YEP {F}(s u t:state 64 F)bs tx:
mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.

Lemma YiP4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yjr s bs tx msg owns X ->Yb8 X s t ->mark_step s t bs tx.
Proof.
intros((h&os&fs&ws&H&_&_&BT&TF&_&_&_&_&_&B&T&W&Group&_) &
hp&parts&records&zones&old&fresh&index&_&_&Bl&_&_&Ready&_)Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(YAU _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))
as(r&I& (_&Field) &_).
change(Yj s bs 72=panSem.Word(Yx r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(YAU _ _ _ B YaF ltac:(apply in_or_app;right;now left))
as(other&J& (_&Nm) &_).
change(Yj s bs 72=panSem.Word(Yx other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:Yj t bs 72=panSem.Word(Yx r)).
{ rewrite<-Field;unfold Yj.
assert(InBs:YB bs 80(bs+n2w 72)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover(bs+n2w 72)%w(or_introl InBs))
as(b&k&A&C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(YFJ s t hp top r q(YaQ s hp r R)
Q(eq_sym Addr)_).
intros a C.
assert(Cell:Yh9 bs tx msg((os++fs)++ws)a).
{ right;right;right;exists other,(Yx r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj(or_introl(conj Eq eq_refl))C). }
destruct(Cover a Cell)as(p&l&A&D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r(YaQ s hp r R)Field b len Seg Early).
Qed.
End QBg.

Module QDA.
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
Import QbA Qbd QY QZ QOA Qbb Qac Qb9 QayZ QaI QN QR8 Qaq Qas Qkj QboA QaQ QaW Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YiP5 {F}(s t:state 64 F)bs:=
forall spec,List.In spec block_rows ->forall z h br,YaB z h br ->
Yj s bs(record_offset spec)=panSem.Word(Yx br) ->
Yb8(YZ br)z s ->
Yj t bs(record_offset spec)=panSem.Word(Yx br) /\
Yb8(YZ br)z t.

Lemma YiP6 {F}(s:state 64 F)bs:YiP5 s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.

Lemma YiP7 {F}(s u v:state 64 F)bs:
Yl v=Yl u ->YiP5 s u bs ->YiP5 s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(Yj(Yl v)bs(record_offset spec)=panSem.Word(Yx br) /\
Yb8(YZ br)z(Yl v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.

Lemma YiP8 {F}(s u v:state 64 F)bs:
YiP5 s u bs ->YiP5 u v bs ->YiP5 s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm&K).
exact(B spec I z h br R Nm K).
Qed.

Lemma YiP9 {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe s hp r) ->
List.NoDup(map Yx((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->Yb8(scan_kept s bs tx(os++fs))s t ->
YiP5 s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(YhTD s t _ bs 80(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))
ltac:(pose proof(Yh23 spec J);lia)Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&T& ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(YAU _ _ _ B spec J)as(q&I& (_&Stamp) &_).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:YZ br(Yx br)88)by(left;auto).
pose proof(proj2(Yda z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->Yj s(Yx br)i=Yj z(Yx br)i).
{ intros i Low;unfold Yj;apply(Old _ _ _ Head).
unfold YB;rewrite Yq by lia;lia. }
assert(Same:br=q).
{ pose proof(YqK s hp q(Rd q Incl))as Read.
rewrite<-Addr in Read;unfold YBH,YNP in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(YqK z h br(YaQ z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans(Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+destruct Bound as((_&M) &_);change(Yj s bs 72=panSem.Word(Yx mark))in M.
change(Yx q<>theWord(Yj s bs 72));rewrite M.
rewrite<-!List.app_assoc in ND;apply(YeYp prefix _ q mark ND I);now left.
+destruct(YAU _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))
as(codeRow&Ic& (_&Code) &_).
change(Yj s tx 40=panSem.Word(Yx codeRow))in Code.
change(Yx q<>theWord(Yj s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeYp(prefix++[mark])_ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End QDA.

Module Q9i.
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
Import Qbd QY QOA Qbb QDA QAB QV4 QN QR8 Qas QboA QaQ Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiPA {F}(mid s:state 64 F)bs tx sources:
w2n bs+72<dimword 64 ->YqQ mid s bs tx sources ->
YiP5 mid s bs.
Proof.
intros Fit(h&os&fs&Bl&_&Ready&_&Keep)spec J z h0 br R Name Old.
pose proof(eq_trans(YhTD mid s _ bs 72(record_offset spec)Keep
(or_introl(conj eq_refl eq_refl))(Yh23 spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(YAU _ _ _ Bl spec J)as(cur&InB& (_&B) &_).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur(or_introl InB))as I.
assert(Same:cur=br).
{ refine(YFJ z s h0 h br cur(YaQ z h0 br R)
(Ready cur I)(eq_sym Addr)_).
intros a C;refine(eq_trans(Keep(Yx br)88 a _ C)
(Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End Q9i.

Module Q9j.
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
Import QbA Qbd QY QZ QOA Qbb Qac Qb9 QayZ QaI QN QR8 Qaq Qas Qkj QboA QaQ QaW Qcj QBg Q9i Qc3q Qbz QV4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YiPB {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe s hp r) ->
List.NoDup(map Yx((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->Yb8(scan_kept s bs tx(os++fs))s t ->
(forall r,List.In r os ->Yx r=Yaa(memory s)bs 72 ->YaB s hp r) ->
(forall r,List.In r os ->Yx r<>Yaa(memory s)tx 40 ->
forall a,YB(Yx r)88 a ->memory t a=memory s a) ->
mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(YAU _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))
as(q&I& (_&Stamp) &_).
change(Yj s bs 72=panSem.Word(Yx q))in Stamp.
rewrite(YhTD s t _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl))ltac:(lia)Fit),Stamp in Field.
injection Field as Addr.
assert(Q:YaB s hp q).
{ apply(Fresh q I);change(Yx q=theWord(Yj s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(YFJ s t hp h q row(YaQ s hp q Q)
R(eq_sym Addr) (Header q I _)).
destruct(YAU _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))
as(codeRow&Ic& (_&Code) &_).
change(Yj s tx 40=panSem.Word(Yx codeRow))in Code.
change(Yx q<>theWord(Yj s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeYp os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q(YaQ s hp q Q)Stamp b len Seg Early).
Qed.
End Q9j.

Module QSA.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qb7Z Qas QbR Qcj Qb9 Qae.

Import QM9 Qaq QzK.
Open Scope N_scope.

 
Definition YiPC(dir buf limit:word 64)(keep:word 64->N->Prop)b len:=
w2n dir<=w2n b/\ w2n b+len<=w2n limit/\ YU b len buf 64/\
forall p k,keep p k ->YU b len p k.

Definition Yxj {F}(s:state 64 F)dir buf limit keep:=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b len,YZ ix b len ->YiPC dir buf limit keep b len.

Lemma YiPD {F}(s t:state 64 F)dir buf limit keep:
Yro s t ->Yxj s dir buf limit keep ->
Yxj t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0&P&G&I);exact(W h0 r P G I).
Qed.

Lemma YiPE {F}(s:state 64 F)dir buf limit keep:
Yxj s dir buf limit keep ->YMu s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L&U&_);auto.
Qed.




Lemma YiPF {F}(s:state 64 F)dir buf limit keep hp ix:
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->(forall b len,YZ ix b len ->YiPC dir buf limit keep b len) ->
Yxj s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya7 s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End QSA.

Module QcTZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgG Qpq QbR Qar Qje QY QT Qah Qb70 QNG Qb76 QbG QZ QQ Qa8 QSA Qbz Qb7f QBh Qjz QaI Qaq Qas Qaz QzK Qaxi Qb73 Qb71 Qb72 Qb74 QaQ Qad Qa5 Qbt QaW.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem YiPG(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yaj bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybe s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
Yxj s dir buf tx reserve ->
w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Yaa(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yezq hp top X Y) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet) /\ Yro s t/\ Yxj t dir buf tx reserve/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(Yezt s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&MF&FP&_&Ts&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YZ q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QgG.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(Yezm s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Top as(top&Pt&Al&Grow).
assert(Addr:Yaa(memory s)tx 40=Yx q).
{ unfold Yaa;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yx q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Live:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0&Wi&Wide&Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(YfF s t hp top _ _ _(table_lanes item)_ Old(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(Yha _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo&Size&End).
destruct(Window b len Seg)as(Left&Right&_);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(YtS s hp q c k Row Src);left;lia. }
destruct Accounts as(_&Base&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
split;cycle 1.
{ split;[exact(Yf0v s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YiPF t dir buf tx reserve top item NamedT Live(Span hp item H Named Ready60))|].
unfold Yaa;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq&_)&_);destruct Dir as(_&_&LD&_);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
refine(Yf0y t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:Yezn s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(Yezo X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End QcTZ.

Module QcTa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbG Qcl QaO QOA QBg QeH QYf QAy Qb2z Qbj Qb1 Qb7G QaA QY Qb9 QaW Qbb QZ QaQ QU Qa5 Qar QaI Qxb Qb7H Q65 QQ QG QN Qbs Qbt Qcj Qbd Qas Qaq QJ QaR Q1x Qad QbA QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiPH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->
exists hp,Yo s hp/\YaB s hp r/\Yj s bs 72=Word(Yx r)) ->
mark_step s t bs tx.
Proof.
intros(_&hp&parts&records&zones&old&fresh&index&H&_&Bl&_&_&Ready&_)Back X Prev h r R Name b len Seg Early.
destruct(YAU _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))
as(q&I& (_&Stamp) &_).
change(Yj t bs 72=Word(Yx q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0&_&R0&Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(Ya7 t h hp r q R
(YaQ t hp q Q)Addr).
subst r;exact(Prev h0 q(YaQ s h0 q R0)Slot b len Seg Early).
Qed.

Theorem YiPI {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBB p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(Yf0G s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Rest).
assert(Own:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YZ r b len ->YU buf 64 b len) ->YBH t(Yx r)=YBH s(Yx r)).
{ intros rr Rdy A;assert(S:YZ rr(Yx rr)88)by(left;auto).
pose proof(Yda s hp rr _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx rr)off=Yj s(Yx rr)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YBH,YNP;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yx q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ(or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,YZ q b len ->YU buf 64 b len)
by(intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)).
assert(E:r=q)by(rewrite<-(YqK t h r Rt),<-Id,(Same q Live Away);exact(YqK s hp q(YaQ s hp q Live))).
subst r;exact(Cov hp q(YaQ s hp q Live)S).
Qed.
End QcTa.

Module QcTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKS QXz Qb3N Qb7R QaA Qpq Qcw QAy QbR Qxb Q65 Qes Qb7g Qar Qsr Qd7 Qje QT Qah Q95 QU QbG Qan QZ Qaj Qass Qb7G QfH QQ QcB Qab Qai ProtectedGlobal QJ Qb9 QSA Qbz Qb7f Qb7D QBh Qjz Qcq Qaq Qas QG QzK Qaxi Qb73 Qb7F Qb71 Qb72 QEJ Qad Qa5 Qcj Qau9 Qf7 Qgg.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.

Local Abbreviation allocation:=(YhF false).
Theorem YiPJ(reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBB p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->YBq s bs X ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
Yxj s dir buf tx reserve ->evaluate(p,s)=(None,t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X t dir packet) /\Yro s t/\ Yxj t dir buf tx reserve/\Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yf0J s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yf0G s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
assert(Ret:YaB t hp item).
{ destruct Ready60 as(Base&WidthI&Wide&Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YiPC,YU in*;unfold YB in C;lia. }
split;[|split;[exact(Yf0v s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(Yf0y t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(Ypj s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YB,YU in*;lia.
- apply(YiPF t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold Yaa;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&Tx&_).
rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem YiPK(reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgN s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
Yby s msg ->Yxj s dir buf tx reserve ->YBc s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet) /\
Yro s t/\ Yxj t dir buf tx reserve/\YBc t/\Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfqx initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(Yf0D initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>Yezn s hp dir registry R ks ns ord half parts records zones b len \/YZ item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yum keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(Yezo X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yav(Yum keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yf0z _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeDf initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YiPC,YU in*;unfold YB in C;lia. }
split;[|split;[exact(Yf0v s t hp top item H Named Ready60 NamedT Ret)|split;[exact(YiPF t dir buf tx reserve top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yf0y t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Ypj s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezn s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YB,YU in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya7 t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=YdA ix arrays).
{ apply(Ya7 t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)))by(rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yf10 s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Yaa;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem YiPL(reserve:word 64->N->Prop)input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X en dir packet) ->
Yxj en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdN last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X last dir packet) /\ Yro en last/\ Yxj last dir buf tx reserve/\Yaa(memory last)tx 40=Yaa(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(Yf0X input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YeqO input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJO en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yho after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:Yv1 dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YjQ en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir&_);pose proof(Yha _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YB in C;lia. }
split;[|split;[exact(Yf0v en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yf0y last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Ypj en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:Yezn en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yf0F X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yezo X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YB in C;lia.
- exact(YiPF last dir buf tx reserve next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Yaa;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcTb.

Module QcTc.
Import QBg QcTa.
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
Import QbKR QbKT QbKS QXz Qb7Y Qbnf Qc3h Qb7U Qb7J Qb7i Qb7W Qb7V QaA Qpq Qb7h Qb7S Qb7T Qcw QbV Qbd QAy QbR Qxb Q65 Qc3g Qb7g QeG Qar QhV Qje QY QT Qah Q95 QU Qno Qau QbG Qan QZ Qaj QfH Qb7H Qb66 QCS Qb7d QbKP Q2o QQ QLb QcB QTt Qab Qai Qb7n QiL Qaf QJ QaV Qac Qb9 QSA QcTb Qbz Qb7f Qb3i QYf QBh QeH Qjz Qoh Qaa QGO QaI QN QO3 Qaq Qas QG QzK Qaxi Qb73 Qb71 Qb72 QaQ Qad Qa5 Qbt QaW Qcj.
Open Scope N_scope.
 
Lemma Y1V {F}(s t:state 64 F)dir buf tx reserve:
Yl t=Yl s ->Yxj s dir buf tx reserve ->Yxj t dir buf tx reserve.
Proof. intros E;exact(YiPD s t dir buf tx reserve(YCW s t E)). Qed.

Theorem YiPM(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgN s t X in mapped s ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yx r=dst ->forall c k,YZ r c k ->X c k) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yxj s dir buf tx reserve ->Yf11 s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
(br=YaF ->mark_step s t bs tx) /\
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet) /\
Yro s t/\ Yxj t dir buf tx reserve/\Yf11 t dst/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yf0Z s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YerC s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YZQ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(Yf0Y s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybl s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya7 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yx item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item0))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(Yha _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Ykj s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(Yfg(YZ item0)r)(Yf0z r item0 Separated)b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0&os0&fs0&ws0&Ptr&_&_&Low&High&FM&MF&FH&_).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(YiP2 s t bs tx hp top r q(YaQ s hp r Ready)_(YaQ t top q New)_ ltac:(lia) (eq_trans IdT(eq_sym Id))Origin).
- rewrite Id;exact D.
- rewrite IdT;change(Yj s bs 72=Word dst)in D;rewrite<-D;unfold Yj.
apply(W bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(Yf0v s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(YiPF t dir buf tx reserve top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yf0y t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezn s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(Yezo X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ykj s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(Yfg(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya7 t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya7 t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yf10 s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Yaa;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiPN(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
Yxj s dir buf tx reserve ->Yf11 s(Yaa(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
mark_step s t bs tx/\
Yro s t/\Yxj t dir buf tx reserve/\Yf11 t(Yaa(memory t)bs 72) /\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet) /\
forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->forall b len,YZ r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YIs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yx r=Yx q ->forall b len,YZ r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yo(Yl en)hp)in P;now rewrite Entry in P|change(YaB(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Yaa(memory s)bs 72=Yx q)by(change(theWord(Yj s bs(record_offset YaF))=Yx q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(YiPM reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Y1V s en dir buf tx reserve Entry Span)(Yf14 s en _ Entry Away)Body)
as(MarkStep&FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(Yf0Z en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final&W&top&row&Hp&R&Id&All).

set(Y:=YgN en fin X)in*.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Yaa(memory t)bs 72=Yx q).
{ change(Yaa(memory(Yl t))bs 72=Yx q);rewrite Exit;unfold Yaa;change(theWord(Yj fin bs 72)=Yx q);rewrite Cell;change(theWord(Yj en bs(record_offset YaF))=Yx q);rewrite D;reflexivity. }
split;[exact(YEP s en t bs tx(YLB s en bs tx Entry)(YEP en fin t bs tx(MarkStep eq_refl)(YLB fin t bs tx Exit)))|].
split;[exact(YEs s en t(YCW s en Entry)(YEs en fin t Origin(YCW fin t Exit)))|].
split;[exact(Y1V fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(Yf14 fin t _ Exit ApartF)|split]].
- change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YIs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaB fin hp r)by(change(YaB(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yx r))by(change(Yj(Yl t)bs 72=Word(Yx r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya7 fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yj en bs 72=Word(Yx q))in D;congruence).
subst r;exact All.
Qed.
Theorem YiPO(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
Yxj s dir buf tx reserve ->Ysh s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step s t bs tx/\
Yro s t/\Yxj t dir buf tx reserve/\ Ysh t bs/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjr s bs tx msg owns X ->Yjr t bs tx msg owns Y) /\YLj s t/\Yf0i t bs Y/\YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yph block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YLB s t bs tx Eq)|]. split;[exact(YCW s t Eq)|]. split;[exact(Y1V s t dir buf tx reserve Eq Span)|split;[exact(YK4 s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Yaa(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YRX s t bs tx msg owns X Eq)|];split;[exact(YFQ s t Eq)|split;[exact(Yf0j s t bs X Eq Cover)|]];exact(YIs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YIs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yj en bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yo(Yl en)hp)in Hp;now rewrite Entry in Hp|change(YaB(Yl en)hp r)in R;now rewrite Entry in R|change(Yj(Yl en)bs 72=Word(Yx r))in S;now rewrite Entry in S]. }
destruct(YiPN reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(Y1V s en dir buf tx reserve Entry Span)(proj2(YK4 s en bs Entry InitialSep))Exec)as(MarkStep&OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Root To),<-(Ylf input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(Yf0a en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(Yf0c input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(Yf0d input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(YiPL reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YIs fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(Y1V fin before dir buf tx reserve Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:Ysh fin bs)by(exact(conj(Yf1G en fin Am OriginM(proj1(YK4 s en bs Entry InitialSep)))ApartM)).
assert(SepW:Ysh last bs).
{ apply(Yf1H before last bs OriginW);[|exact(Yf1I last bs tx msg fence first owns(proj1 Done))|exact(YK4 fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split.
{ exact(YEP s en t bs tx(YLB s en bs tx Entry)
(YEP en fin t bs tx MarkStep
(YEP fin before t bs tx(YLB fin before bs tx Next)
(YEP before last t bs tx
(YiPH before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yei last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done)Bw)
(YLB last t bs tx Exit))))). }
split;[exact(YEs s en _(YCW s en Entry) (YEs en fin _ OriginM(YEs fin before _(YCW fin before Next) (YEs before last _ OriginW(YCW last t Exit)))))|].
split;[exact(Y1V last t dir buf tx reserve Exit SpanW)|split;[exact(YK4 last t bs Exit SepW)|split]].
{ change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;change(Yaa(memory last)tx 40=Yaa(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Yaa(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yf0P en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YRX s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YRX last t bs tx msg owns Y Exit).
exact(Yf0g input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YRX fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YCo s en t(YFQ s en Entry)(YCo en fin t _(YCo fin before t(YFQ fin before Next)(YCo before last t _(YFQ last t Exit))))).
- exact(Yf0a en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(Yf0c input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(Yf0j last t bs Y Exit);intros hp r H R S.
destruct(Yf0d input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(Yf0j fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YIs last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.

Theorem YiPP(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yrq false)s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->Yby s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
Yxj s dir buf tx reserve ->Ysh s bs ->evaluate(Yrq false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\
Yro s t/\Yxj t dir buf tx reserve/\Ysh t bs/\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjr s bs tx msg owns X ->Yjr t bs tx msg owns Y) /\YBq t bs Y/\YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ Full).
destruct(Ye7E false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhY g aw addr)by(change(YhY(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
assert(SgT:=YIs s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(YiPO reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y1V s g dir buf tx reserve En Span)(YK4 s g bs En InitialSep)Read ltac:(lia))as(MarkStep&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yo a h ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx r)) ->YaB a h r ->forall b len,YZ r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YCo s g a(YFQ s g En)(YCo g m a Origin(YFQ m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yfqu input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Yei g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YnK s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YIs m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YK4 m a bs After SepM)as SepA.
destruct(YiPK reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YnK m a msg After Sep)(Y1V m a dir buf tx reserve After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(Yfqx start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YnK m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:Ysh z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Yf1I z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yx r=theWord(Yj z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(Yfqw start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yo in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yx r=theWord(Yj a bs 72));now rewrite B0. }
split.
{ exact(YEP s g t bs tx(YLB s g bs tx En)
(YEP g m t bs tx MarkStep
(YEP m a t bs tx(YLB m a bs tx After)
(YEP a z t bs tx
(YiPH a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yei z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI)
(Yfqw start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc))
(YLB z t bs tx Exit))))). }
split;[exact(YEs s g _(YCW s g En) (YEs g m _ OriginM(YEs m a _(YCW m a After) (YEs a z _ OriginS(YCW z t Exit)))))|].
split;[exact(Y1V z t dir buf tx reserve Exit SpanZ)|split;[exact(YK4 z t bs Exit SepZ)|split]].
{ change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-En;change(Yaa(memory z)tx 40=Yaa(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Yaa(memory z)tx 40)After). }
exists(YgN a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YRX m a bs tx msg owns Y After(Track(YRX s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yfqy start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yrx m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yei m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YnK m a msg After Sep)Alloc Y Ca)as Cz.
apply(YRX z t bs tx msg owns _ Exit).
exact(Yf0O z bs tx msg owns Y(YgN a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YIs z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yf0I z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(Yfqw start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yrx m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yei m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(Yf0j m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya7 z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem YiPQ(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y u dir packet) /\ Yxj u dir buf tx reserve/\Ysh u bs/\Yaa(memory u)tx 40=Yaa(memory en)tx 40/\Yro en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YdC x ->reached YdC x(Yh guestFn_idx_start_account)en ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBq en bs X ->Reg en X ->
aligned 3 buf ->Yby en msg ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step en t bs tx/\
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjr en bs tx msg owns X ->Yjr t bs tx msg owns Y) /\YBq t bs Y/\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx/\Reg a X/\(Yjr en bs tx msg owns X ->Yjr a bs tx msg owns X) /\YBq a bs X/\Yby a msg).
set(Post:=fun a=>mark_step en a bs tx/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjr en bs tx msg owns X ->Yjr a bs tx msg owns Y) /\YBq a bs Y/\Reg a Y).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YIs u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y1V u v dir buf tx reserve E Span)(conj(YK4 u v bs E S)(conj(eq_trans(f_equal(fun z=>Yaa(memory z)tx 40)E)W)(YEs en u v OrU(YCW u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(Hist&T&Cx&Mk&A);split;[exact(YEP en a b bs tx Hist(YLB a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj(fun Ce=>YRX a b bs tx msg owns X E(Cx Ce))(conj(Yf0I a b bs X E Mk)(YnK a b msg E A)))). }
assert(After:forall a b,Yl b=Yl a ->Post a ->Post b).
{ intros a b E(Hist&Y&Ext&Cx&C&T);split;[exact(YEP en a b bs tx Hist(YLB a b bs tx E))|]. exists Y;exact(conj Ext(conj(fun Ce=>YRX a b bs tx msg owns Y E(Cx Ce))(conj(Yf0I a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(After(Yl t)t(eq_sym(Id t))).
refine(YhUI false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj(YLB en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable)))))Run).
- intros a(Hist&T&Trk&I0&_);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YLk a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiPJ reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhUJ a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Ysh b bs).
{ apply(Yf1H a b bs Origin);[|exact(Yf1I b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEs en a b OrA Origin)))))).
split;[exact(YEP en a b bs tx Hist(YiPI a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _(conj Cb(Yf0H a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(Yf0h a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh1G start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr&aw&Arg&Slot&Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaH=Some(ValWord nib))by(rewrite(Ylf input ctxt s0 k out a _ D Root OA),<-(Ylf input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yrq false)a)in Reach;pose proof(YaO _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiPP reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep&Origin&SpanB&SepB&WB&Y&Ext&Step&Covered&Done).
split;[exact(YEP en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEs en a b OrA Origin)))))))).
Qed.
End QcTc.

Module QMg.
Import Qc3Q.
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
Import Qc3X QXz Qb64 Qayr Qc3l Qb7I Qb7K QaA Qiz QbV QbR QeG Qar Qjw QhV QnS QY QT Qah Qc3U Q95 Qc3W QU QbG Qan QZ Qaj QfH QxP Qb66 QCn Qb7o Qb7d QauS Qc3S Qc3f Qc3T Qc3R QeA QQ Qa8 QcB Qab Qai QdA Qb7n Qb79 Qaf QJ QaV Qc3Y Qac QSA QcTZ QcTc Qbz QawE QYf QBh QeH Qjz Qaa QaI QaR QN QO3 Qb65 Q1x Qb63 Qaq Qas Qa2 QG Qaz Qvo QzK QaQ QfP Qco QbO Qad Qayt QN1 QFm Qasb QdT QjK.
Open Scope N_scope.
 
Definition YsF(reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
YdN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X u dir packet) /\
Yxj u dir buf tx reserve/\Ysh u bs/\w2n tx<=w2n(Yaa(memory u)tx 40) /\named_storage_index_covered u X.
Lemma YWO(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl v=Yl u ->YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YsF reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YIs u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(Y1V u v dir buf tx reserve E Span)|split;[exact(YK4 u v bs E S)|]]].
split;[change(w2n tx<=w2n(Yaa(memory(Yl v))tx 40));now rewrite E|exact(Yf1M u v X X(YCW u v E)(fun _ _ H=>H)Cov)].
Qed.
Theorem YiPR(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->YdN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X u dir packet) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
Yxj u dir buf tx reserve ->Yro u z/\ Yxj z dir buf tx reserve/\Yaa(memory z)tx 40=Yaa(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y0m)by(change(List.In cmd(map snd YsO));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeEZ cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yf0s start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))
as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yf0v u z hp top ix H Named Ready60 ltac:(rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(YiPF z dir buf tx reserve top ix);[rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold Yaa;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.

Theorem YiPS(reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u/\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
reached Ybo en YbN b ->reached YbN b YdC x ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->Yby x msg ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached YdC x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->
YlC YdC x Inv2(Yv7 YeyY) ->
evaluate(YdC,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YWO reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(Yzm u v bs tx buf arr msg owns X E Mk)]|exact(YnK u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlC YdC x Inv2 Qb64.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qb64.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeU YdC x site caller f args body ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _ C Here)in Look.
unfold Yv7 in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)YsO).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[YsO List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(YZQ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yf1K start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YiPR reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yf0L start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:Ysh last bs).
{ apply(Yf1H u last bs Origin);[|exact(Yf1I last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(Yaa(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yf1M u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YeyX start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yf08 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yf0L start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yf0Q start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YeyZ start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlC YdC x Inv2(fun f=>Yv7 QawE.scan_readers f||Qb64.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeIK YdC x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yl z)z eq_refl).
apply(Y2x YdC x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.

Theorem YiPT(reserve:word 64->N->Prop)input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u/\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->reached YbN b YdC x ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->
FLOOKUP(globals x)YbA=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby x msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached YdC x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YdC x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry x ->evaluate(YdC,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YP _ _(proj1 M)_ _ Sx)as C.
refine(YiPS reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(Yn _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||Yv7[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeU YdC x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhU1 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)YbA=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))YbA=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaH=Some(ValWord nib));now rewrite Fr).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhU0 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yrx x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnK x u msg Fr Stable)Ev ltac:(lia))
as((Tf&Sf) &Obs).
destruct(YWO reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(Yzm x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YiPQ reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YCW u u eq_refl)))))Align(YnK x u msg Fr Stable)Ev ltac:(lia))as(_&Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n tx<=w2n(Yaa(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yf06 u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhUE input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yrx x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnK x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhU7 u fin bs tx msg fence first owns Y(proj1(Yrx x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(Yzm fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YWO reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yf1M u fin X0 Y EndOrigin Ext CovIx))))))|exact(YnK fin(Yl fin)msg eq_refl Sf)]|].
pose proof(Yvj x u fin tx(YfM owns lo bs arr buf) (YGS x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Yv7 in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeU YdC x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct(Yf09 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YiPG reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(YgN u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yezu u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n tx<=w2n(Yaa(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:Ysh fin bs).
{ apply(Yf1H u fin bs Origin);[|exact(Yf1I fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhU6 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhU6 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YBq fin bs(YgN u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhU3 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(YgN u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhU2 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnK(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhTy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(YgN u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YWO reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yf1M u fin X(YgN u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(Yzm fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YnK fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_&_&_&_&base&len&Own&Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End QMg.

Module QcTd.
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
Import QXz Qb7Y Qbnf Qc3h Qb7J QYQ QaA Qcw QbV Qbd QbR Q65 Qc3g Qes QeG Qar QhV QY QT QU Qno Qau QbG Qan QZ Qaj QfH Qb7H Qb66 QCS Qb7d Q2o QaH QQ QLb QcB QTt Qab Qai Qbs Qb7n ProtectedGlobal QiL Qaf QJ QaV Qac Qb9 QSA QcTc QcTb Qbz QBh Qjz Qcq QlS Qoh Qaa QGO QaI QN QO3 Qaq Qas QG Qkj QzK Qad Qa5 Qbt Qcj Qau9 Qf7 Qgg.
Open Scope N_scope.

 

Theorem YiPU(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yrq false)s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->Yby s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
Yxj s dir buf tx reserve ->Ysh s bs ->(forall h b len,Yo s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) ->
(forall b len,K b len ->YU b len buf 64) ->
(forall h r,Yo s h ->Ybe s h r ->Yj s bs 72=Word(Yx r) ->Yav K r) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->Yav(Yum K buf)r) ->
evaluate(Yrq false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb8 K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ Full).
destruct(Ye7E false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhY g aw addr)by(change(YhY(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
assert(SgT:=YIs s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(YiPO reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y1V s g dir buf tx reserve En Span)(YK4 s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).

pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybl s bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yj s bs 72=Word(Yx q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yo g hs)by(change(Yo(Yl g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yl g)=Yi);rewrite En;exact C).
destruct(Yho(YRo false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Yb8 K s m).
{ destruct(Yph block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yl m)c=memory s c);rewrite Fm;change(memory(Yl g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yl en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yl g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yan en2 bs 72(Yx q))by(change(Yan(Yl en2)bs 72(Yx q));rewrite Entry2;change(Yan(Yl g)bs 72(Yx q));rewrite En;exact Slot72).
destruct(YoQ en2 fin2 bs(Yx q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybe en3 hs q)by(exact(YCO en2 en3 hs q Entry3(YCO g en2 hs q Entry2(YCO s g hs q En Rq)))).
assert(H3:Yo en3 hs)by(change(Yo(Yl en3)hs);rewrite Entry3;change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yl en3));rewrite Entry3;change(mapped(Yl en2));rewrite Entry2;change(mapped(Yl g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YB b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Ykj en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(Yfg K q)Kq b len Kb)Cc). }
assert(He2:Yo en2 hs)by(change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
destruct(Yho(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yo before hb)by(change(Yo(Yl before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ G Visit2))),<-(Ylf input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit2)as TimeW;change(evaluate(YRo false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YB b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YjQ before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yl m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yl before)c=memory s c);rewrite Next2;change(memory(Yl fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yl en3)c=memory s c);rewrite Entry3;change(memory(Yl en2)c=memory s c);rewrite Entry2;change(memory(Yl g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yo in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yo in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YLj s m)by(exact(YCo s g m(YFQ s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yo in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yo a hm)by(change(Yo(Yl a)hm);rewrite After;exact Hm).
assert(RA:YaB a hm ai)by(change(YaB(Yl a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx ai)))by(change(FLOOKUP(globals(Yl a))(Yag false)=Some(ValWord(Yx ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,Yum K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeDf start a z hm ai buf ret K M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yl t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YU in Sa;lia].
change(memory(Yl a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
Theorem YiPV(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y u dir packet) /\ Yxj u dir buf tx reserve/\Ysh u bs/\Yaa(memory u)tx 40=Yaa(memory en)tx 40/\Yro en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YdC x ->reached YdC x(Yh guestFn_idx_start_account)en ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBq en bs X ->Reg en X ->
aligned 3 buf ->Yby en msg ->(forall h b len,Yo en h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) ->
(forall b len,K b len ->YU b len buf 64) ->
(forall h r,Yo en h ->Ybe en h r ->Yj en bs 72=Word(Yx r) ->Yav K r) ->
(forall h r,Yo en h ->YaB en h r ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)) ->Yav(Yum K buf)r) ->
evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb8 K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yjr en bs tx msg owns X ->Yjr a bs tx msg owns X) /\YBq a bs X/\Yby a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en/\be a=be en/\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YIs u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y1V u v dir buf tx reserve E Span)(conj(YK4 u v bs E S)(conj(eq_trans(f_equal(fun z=>Yaa(memory z)tx 40)E)W)(YEs en u v OrU(YCW u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YRX a b bs tx msg owns X E(Cx Ce))(conj(Yf0I a b bs X E Mk)(YnK a b msg E A)))). }
assert(SameFr:forall a b,Yl b=Yl a ->Same a ->Same b).
{ intros a b E(G&Dm&Bm&Mm);split;[intro gk;change(FLOOKUP(globals(Yl b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yl b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yl b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yl b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
 
pose proof Initial as(Ren&SpanEn&SepEn&_&_).
pose proof(proj1 Ren)as(hen&os&fs&ws&Hen&_&Mx&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&_).
destruct(Ybl en bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YZ q c w ->YU c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YU in*;lia. }
destruct(proj2 Ren)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&_&ReadyAI&_&BufAI&_).
assert(hc=hen)by(unfold Yo in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a ->
(forall h b len,Yo a h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) /\
(forall h r,Yo a h ->Ybe a h r ->Yj a bs 72=Word(Yx r) ->Yav K r) /\
(forall h r,Yo a h ->YaB a h r ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx r)) ->Yav(Yum K buf)r)).
{ intros a(Ga&Da&Ba&Ma).
assert(HA:forall h,Yo a h ->h=hen)by(intros h H;unfold Yo in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq&Wq&Wideq&Cq).
assert(Rqa:Ybe a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(Yly en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yj a bs 72=Yj en bs 72).
{ unfold Yj;apply Ma;rewrite Yq by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Ya7 a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yj en bs 72=Word(Yx q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La&Wa&Widea&Ca).
assert(Raa:YaB a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(YfF en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YU in A;destruct C;lia. }
assert(r=ai).
{ apply(Ya7 a hen hen r ai(YaQ a hen r R)(YaQ a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }

cut(Yb8 K en(Yl t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YhUI false en buf(fun a=>Pre a/\Same a)(fun a=>Yb8 K en a)_ Me _ _ t ret KB
(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_& (_&_&_&Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta&Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YLk a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yl a)a(eq_sym(Id a))Sa0)as(Ga&Da&Ba&Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db&_&Bb&_).
split;[intro gk;rewrite<-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(YvW gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiPJ reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhUJ a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Ysh b bs).
{ apply(Yf1H a b bs Origin);[|exact(Yf1I b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEs en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yf0H a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(Yf0h a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yei a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta&Sa0)Ev.
pose proof(SameFr(Yl a)a(eq_sym(Id a))Sa0)as Sa.
destruct(Yh1G start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr&aw&Arg&Slot&Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaH=Some(ValWord nib))by(rewrite(Ylf input ctxt s0 k out a _ D Root OA),<-(Ylf input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yrq false)a)in Reach;pose proof(YaO _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa1).
pose proof(Moved a Sa)as(MB&M72&MAI).
pose proof(YiPU reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
Qed.
End QcTd.

Module Qdr.
Import QBg Q9j Qac QDA.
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
Import words alignment.
Import QXz Qayr QaA QgG Qc2v QbV Qbd QbR Qes QeG Qar QhV QnS QY QT Qah Qb70 Q95 QNG QU QbG Qan QZ Qaj QfH QauS QQ Qa8 QcB Qbb Qab Qai QdA Qbs Qaf QJ Qb9 QSA QcTZ QMg QcTd QcTc Qbz QBh QeH Qjz Qcq QlS Qaa Qbj QaI QN Qc4U Qc3q QR8 QO3 Q1x Qaq Qas QG Qaz Qvo Qkj QzK Qy6 QaQ Qco QbO Qad Qbt Qbnb QaW Qcj Qayt QN1.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yag true)YeEZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_snapshot {F}(s t:state 64 F)bs tx:=
YiP5 s t bs/\mark_step s t bs tx.

Lemma Yjj {F}(s:state 64 F)bs tx:account_snapshot s s bs tx.
Proof. exact(conj(YiP6 s bs)(YLB s s bs tx eq_refl)). Qed.

Lemma YdZ {F}(s u v:state 64 F)bs tx:
Yl v=Yl u ->account_snapshot s u bs tx ->account_snapshot s v bs tx.
Proof.
intros E(B&M);exact(conj(YiP7 s u v bs E B)
(YEP s u v bs tx M(YLB u v bs tx E))).
Qed.

Lemma Yci {F}(s u v:state 64 F)bs tx:
account_snapshot s u bs tx ->account_snapshot u v bs tx ->account_snapshot s v bs tx.
Proof.
intros(B&M)(C&N);exact(conj(YiP8 s u v bs B C)(YEP s u v bs tx M N)).
Qed.

 

Theorem YiPW(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs tx buf arr dir hu os fs:
memaddrs v=memaddrs u ->be v=be u ->Yo u hu ->
List.Forall2(YaR u bs)(block_rows++[YaF])os ->List.Forall2(YaR u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe u hu r) ->
w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,Yo v h ->w2n hu<=w2n h) ->
Yb8(scan_kept u bs tx(os++fs))u v ->Yro u v ->
Yxj v dir buf tx reserve ->w2n tx<=w2n(Yaa(memory v)tx 40) ->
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
pose proof(proj1(proj2(Span hv ix Hv G' I' c k Sg)))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YhTC _ _ _ _ B' In)as(spec&Is&Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))Yf1c Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YhTC _ _ _ _ T' In)as(spec&Is&Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yf1d Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.

Theorem YiPX(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YsF reserve z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yj8 u bs tx buf arr ->(YOR u z tx/\account_snapshot u z bs tx) /\Yj8 z bs tx buf arr/\(forall a,YB tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rz as(InputZ&SpanZ&SepZ&FloorZ&_).
destruct(YiPR reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin&_&_).
pose proof(YhUS u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Fresh.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions&_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(top&more&rs&zs&Grow&_&End&Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybe u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(Ysz u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Ysz u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs&Trr&_).
assert(Kept:Yb8(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yo z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yo in Pt,P';rewrite Pt in P';injection P' as<-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u z bs tx).
{ refine(YiPB u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept _ _).
- intros r Ir;exact(Fresh hp r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r Ir _ a C;exact(Keep _ _ a(Sep r(in_or_app _ _ _(or_introl Ir))_ _(or_introl(conj eq_refl eq_refl)))C). }
split;[split;[exact(YhVA u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiP9 u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiPW reserve u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ
(YhUS z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.

Theorem YiPY(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm u bs tx buf arr msg owns X ->
YsF reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yj8 u bs tx buf arr ->(YOR u fin tx/\account_snapshot u fin bs tx) /\Yj8 fin bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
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
assert(Q40:Yx q=Yaa(memory u)tx 40).
{ destruct Slot as(_&G40);change(Yj u tx 40=Word(Yx q))in G40;change(Yx q=theWord(Yj u tx 40));rewrite G40;reflexivity. }
assert(Kept:Yb8(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&N72&N40&S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcA u hu _ _ _ _ Live Lr Wide b0 len S)as(B1&B2&B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in Pt,P';rewrite Pt in P';injection P' as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u fin bs tx).
{ refine(YiPB u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(lia)Kept _ _).
- intros r Ir;exact(YhUS u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong hu r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r J N40 a C.
assert(Ir:List.In r(os++fs))by(apply in_or_app;now left).
assert(S:YZ r(Yx r)88)by(left;auto).
assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcA u hu _ _ _ _ Live Lr Wide(Yx r)88 S)as(B1&B2&B3).
apply(Keep(Yx r)88 a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64(Yx r)88 KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _(Yx r)88 c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
split;[split;[exact(YhVA u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiP9 u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiPW reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF
(YhUS fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.

Theorem YiPZ(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:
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
Yj8 u bs tx buf arr ->(YOR u fin tx/\account_snapshot u fin bs tx) /\Yj8 fin bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rf as(InputF&SpanF&SepF&FloorF&_).
assert(Initial:YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X u dir packet) /\ Yxj u dir buf tx reserve/\Ysh u bs/\Yaa(memory u)tx 40=Yaa(memory u)tx 40/\Yro u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(YCW u u eq_refl))))).
destruct(YiPQ reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)
as(MarkStep&Y' &_&_&_& (_&_&_&_&Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(hc=hu)by(unfold Yo in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybe u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(Ysz u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Ysz u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybl u bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yx q=Yaa(memory u)bs 72).
{ destruct Slot72 as(_&G72);change(Yj u bs 72=Word(Yx q))in G72;change(Yx q=theWord(Yj u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YZ r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr&Wr&Wide' &Live).
destruct(YcA u hu _ _ _ _ Live Lr Wide' b len S)as(B1&B2&B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YU in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yo u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YG)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YU b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];unfold YU;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YU in Ap;lia. }
assert(K72:forall h r,Yo u h ->Ybe u h r ->Yj u bs 72=Word(Yx r) ->Yav K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Ya7 u hu hu r q R(Rd q Iq));rewrite Q72;change(Yx r=theWord(Yj u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq&_).
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&N72&_&S)]].
- unfold YU;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yo u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx r)) ->Yav(Yum K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Ya7 u hu hu r ai(YaQ u hu r R)(YaQ u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YU in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YG)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(YiPV reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(Yho(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top&Pt&GrowT).
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in P';rewrite Pt in P';injection P' as<-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(w2n_lt fence).
split;[split;[exact(YhVA u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiP9 u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiPW reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF
(YhUS fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End Qdr.

Module QcTe.
Import QlS.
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
Import Qbd QY QOA Qbb QDA QAB QV4 QN QR8 Qas QboA QaQ Qcj QBg Qdr Qkj QZ Qa5 QaR Qaq QaI Qb9 Qad QbA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiPa {F}(t before:state 64 F)bs tx h os:
memaddrs before=memaddrs t ->be before=be t ->
List.Forall2(YaR t bs)(block_rows++[YaF])os ->
(forall i,i<=48 \/i=72 ->Yj before bs i=Yj t bs i) ->
(forall q,List.In q os ->Ybe t h q/\Yb8(YZ q)t before) ->
account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep.
split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slots;[exact Name|left;cbn[block_rows List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate]|].
destruct(YAU _ _ _ Bl spec(in_or_app _ _ _(or_introl J)))
as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
destruct(Keep q I)as(Q&Same).
assert(q=r).
{ refine(YFJ origin t hp h r q
(YaQ origin hp r R)Q(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Same b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YAU _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))
as(q&I& (_&Field) &_).
change(Yj t bs 72=panSem.Word(Yx q))in Field.
rewrite Slots,Field in Name by lia;injection Name as Addr.
destruct(Keep q I)as(Q&Same).
assert(r=q).
{ refine(YFJ t before h hp q r Q
R(eq_sym Addr)_).
intros a C;exact(Same _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;refine(Prev hp q _ Field b len Seg Early).
destruct R as(Base&Width&Stride&Contents).
split;[exact Base|split;[exact Width|split;[exact Stride|]]].
refine(Yly before t hp hp _ _ _(table_lanes q)_ Contents
(N.le_refl _)Width eq_refl(eq_sym Dom)(eq_sym Byte)_).
intros p k a Piece C;exact(eq_sym(Same p k a Piece C)).
Qed.

Lemma Y25 {F}(t before:state 64 F)bs tx h os:
memaddrs before=memaddrs t ->be before=be t ->
List.Forall2(YaR t bs)(block_rows++[YaF])os ->
(forall i,i<=72 ->Yj before bs i=Yj t bs i) ->
(forall q,List.In q os ->Ybe t h q/\Yb8(YZ q)t before) ->
account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep;exact(YiPa t before bs tx h os Dom Byte Bl
(fun i J=>Slots i ltac:(lia))Keep).
Qed.
End QcTe.

Module QcTf.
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
Import Qb1 Qbd QY Qic QZ Qbb QcTe Qdr Qbj Qaq Qas Qad Qcj.
Open Scope N_scope.
Import ListNotations.

Lemma YiPb {F}(s t:state 64 F)bs tx hp old:
88<=w2n bs ->w2n bs+80<=w2n hp ->
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s hp r) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Low Fit Bl Ready D B Keep.
refine(Y25 s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;pose proof(YaQ s hp r(Ready r I))as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b size Seg)as(L&_&End).
unfold YB in Cell;apply Keep;lia.
Qed.

Lemma YiPc {F}(s t:state 64 F)bs pl rows n bo arr tx:
YHd s bs pl rows n bo arr ->
Yo s tx ->88<=w2n bs ->w2n bs+80<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp&log&buf&old&r&H&_&_&_&_&_&Bl&Gr&_)Ptr Low Fit.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(YiPb s t bs tx tx old Low Fit Bl(fun q I=>proj1(proj1 Gr q I))).
Qed.

Lemma YiPd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:
YaZ s bs pl rows n bo arr tx log builder ->
Yo s hp ->88<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&H&_&_&BT&Th&_&_&Bl&_&_&Gr&_)Ptr Low.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(YiPb s t bs tx hp old Low ltac:(lia)Bl
(fun q I=>proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
Qed.

Lemma YiPe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:
YaZ s bs pl rows n bo arr tx log builder ->
Yo s hp ->88<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&H&_&_&BT&Th&_&_&Bl&_&_&Gr&_)Ptr Low D B Keep.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Y25 s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh&Apart).
pose proof(YaQ s hp r Fresh)as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b size Seg)as(L&_&End).
destruct(Apart(n2w 88)(w2n bs+80-88)b size ltac:(left;do 5 right;split;reflexivity)Seg)as[A|A];
change(w2n(n2w 88:word 64))with 88 in A;unfold YB in Cell;apply Keep;lia.
Qed.
End QcTf.

Module QcTg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QU QVW QaH QQ Qac QcW Qb8K QN Qaq Qas Qbt Qcj Q63.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YiPf {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->
YaU s bs tx msg fence first owns ->
evaluate(delegated_warm,s)=(None,t) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->YB b len x ->
memory t x=memory s x.
Proof.
intros M K Ev Frame Slot G Run b len x Low Size Fit Cell.
destruct(Yd8G s t child tab key M K Ev Frame Run)
as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
assert(Gs:YaU setter bs tx msg fence first owns)
by(change(YaU(Yl setter)bs tx msg fence first owns);rewrite Input;exact G).
destruct Gs as(hp&old&fresh&ws&H&_&Cap&_&_&_&_&_&_&_&_&_&Warm&Gr&_).
destruct(Ybl _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj setter msg 152=Word(Yx selected))in Field.
assert(Name:Yj setter msg 152=Word tab)
by(change(Yj(Yl setter)msg 152=Word tab);rewrite Input;exact Slot).
rewrite Field in Name;injection Name as<-.
assert(I:List.In selected((old++fresh)++ws))by(apply in_or_app;right;rewrite Where;apply in_or_app;right;now left).
pose proof(YaQ setter hp selected(proj1(proj1 Gr selected I)))as Ready.
change(memory(Yl t)x=memory(Yl s)x);rewrite Output,<-Input.
exact(Yf2y setter last hp selected key(n2w 1)rv b len x Ready H Cap Ms T Key V SetRun Low Size Fit Cell).
Qed.
End QcTg.

Module QcTh.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QjI QZ Qd5 Qb9 QayZ QN Qaq Qas QaQ Qad Qee Qbt QaW QeP Qcp Qct.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma YiPg {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns:
YF8 s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->
Yaw s ->Yaw t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r,
(base=tx/\List.In spec tx_rows \/base=bs/\spec=YaF) ->
Yj s base(record_offset spec)=Word(Yx r) ->YaP s hp r ->
YaP t top r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yx item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybl s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya7 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(Yqr t hp top r Grow);apply(Yep s t hp r Tr Dom Byte).
intros x len a Seg C;apply Cold;right;right;right;exists r,x,len;auto. }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YhD s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists top,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists top,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaF q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.

Lemma YiPh {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:
YF8 s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
Yaw s ->Yaw t.
Proof.
intros L Cold Keys Dom Byte.
pose proof L as(H&_&_&_&_&_&_&_&Bs&Ts&_).
refine(YiPg s t bs tx msg fence first hp hp old fresh warm owns L Cold _(N.le_refl _)_ _ Dom Byte);
unfold Yo;now rewrite Keys.
Qed.
End QcTh.

Module QcTi.
Import Qdr QcTe QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QY QU QVW QaH QQ Qac QcTh QaS QcW QayZ QaI QN Qaq Qas Qib Qad Qbt Qcj Q63 QavG Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YiPi {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->
YaU s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
Yaw s ->Yaw t/\account_snapshot s t bs tx.
Proof.
intros M K Ev Frame Slot G BsO TxO MsgO Fit Query Run.
pose proof G as(hp&o&f&w&Hp&Al&Cap&B0&T0&F0&F1&F2&Bs&Ts&_&_&_&_&_&Bounds).
destruct(Yd8H s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
destruct(Yd8G s t child tab key M K Ev Frame Run)
as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YGk(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(YeGd s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h&old&fresh&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OldPeers:forall r,List.In r(old++fresh) ->Yx r<>tab).
{ destruct(Ybl _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yx selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yx pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yx(old++fresh)++map Yx pre)
(map Yx post)(Yx selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
assert(Reusable:YcY s hp owns((old++fresh)++ws)).
{ split;[|exact(proj2 Full)]. intros r I;destruct(proj1 Full r I)as(R&A).
exact(conj(YaQ s hp r R)A). }
pose proof Updated as(_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_).
intro Links;split.
2:{ refine(Y25 s t bs tx hp old Domain Byte Bl _ _).
- intros i J;unfold Yj;apply(Kept bs 80 _ BsO);unfold YB.
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros r I;assert(R:List.In r(old++fresh))by(apply in_or_app;auto).
assert(A:List.In r((old++fresh)++ws))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Reusable r A))|].
intros b len x Seg Cell;exact(Peers r b len x A(OldPeers r R)Seg Cell). }
refine(YiPg s t bs tx msg fence first hp top old fresh ws owns _ _ Top(proj1 Span)BG TG Domain Byte Links).
- unfold YF8;repeat first[assumption|split].
- intros a[B|[T0'|[W|(r&b&len&I&Seg&C)]]].
+exact(Kept bs 80 a BsO B).
+exact(Kept tx 72 a TxO T0').
+apply(Kept fence(w2n first-w2n fence)a MsgO);unfold YB in*;lia.
+exact(Peers r b len a(in_or_app _ _ _(or_introl I))(OldPeers r I)Seg C).
Qed.
End QcTi.

Module Q5S.
Import QcTg QcTf Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qac5 QZ QaZ Qae QcTi QcQD Qct Qac8 QavF QavH Qtc Qs7 QaA QcW QacS Qar Qap QaH QVW QtT Qez Qad Qb2 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Definition YJs {F}(s t:state 64 F)(tx:word 64):=
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YB b len x ->memory t x=memory s x.

Theorem YiPj {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 first ->Yan copied msg 152 first ->
YaU copied bs tx msg fence first owns ->
Yf7 copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
Yaw copied ->evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
Yf7 warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw warmed/\account_snapshot copied warmed bs tx/\YJs copied warmed tx.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Links Run.
pose proof(Yn8 copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Low:88<=w2n bs).
{ destruct Warm as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80 BsO)). }
refine(Yd8b copied last child first key bs tx msg fence first owns
(fun s=>Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw s/\account_snapshot copied s bs tx/\YJs copied s tx)
(fun s=>Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw s/\account_snapshot copied s bs tx/\YJs copied s tx)
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
destruct(YeFf copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))as(G&C).
split;[exact C|split].
2:{ split;[|intros b len x _ _ _ _;exact(f_equal(fun m=>m x)Mem)]. exact(YiPd copied mid bs pl rows n bo arr tx log builder h Group Hp Low Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem)). }
exact(Y5F copied mid bs pl rows n bo arr tx log builder Group G h h Hp TopPtr
(N.le_refl _)Domain Byte(fun _ a _ _ _=>f_equal(fun m=>m a)Mem)Links).
- intros s t fee Ms Es Tables Charge(Before&Live&Snap&Hold).
pose proof(Yn8 s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
destruct(YeGc s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Ms Fr Es G Before Charge)as(Gt&C).
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&Globals&Words).
pose proof G as(hp&os&fs&Ptr&A&Limit&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Charge)as(Domain&_&Byte&_).
split;[exact C|split].
2:{ split.
2:{ intros b len x L Size Fit0 Cell.
refine(eq_trans _(Hold b len x L Size Fit0 Cell)).
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
pose proof Tables as(hh&_&_&_&_&_&Upper&_&_&_&_&HH&_);change(w2n hh<=scratchStart)in Upper;unfold YB in Cell;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yci copied s t bs tx Snap
(YiPd s t bs pl rows n bo arr tx log builder hp G Ptr Low Domain Byte _)).
intros a _ End;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Y5F s t bs pl rows n bo arr tx log builder G Gt hp hp Ptr Stop
(N.le_refl _)Domain Byte _ Live).
intros p a P _ End;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros s t Ms Name Es Ss Field Tables Write(Before&Live&Snap&Hold).
split;[exact(proj2(YeGf s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(YiPi s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write Live)as(Lt&Step).
split;[exact Lt|split;[exact(Yci copied s t bs tx Snap Step)|]].
intros b len x L Size End Cell.
exact(eq_trans(YiPf s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write
b len x L Size ltac:(lia)Cell)(Hold b len x L Size End Cell)).
- intros s Before;exact Before.
Qed.
End Q5S.

Module QcTj.
Import Qaq QcTf Qdr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qb1 Qs7 QaA Qgd QcQD QbR Qar QY Qks QU QVW QacF QbG Qac9 QZ Qap QQb QaH QQ Qab Qbn Qjs QJ Qac Q5S QcW QKg Qaa QavE Qad Qbi Qct Qtc.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YiPk {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydc s child msg ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->
YaU s bs tx msg fence first owns ->Yaw s ->
evaluate(Ywi,s)=(Ydt false rv,t) ->
exists gate ended,
reached Ywi s Yfh gate/\Yl t=Yl ended/\
evaluate(Yfh,gate)=(Ydt false rv,ended) /\
((Yd8e gate ended gate false rv/\YaU gate bs tx msg fence first owns/\
Yf7 gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw gate/\account_snapshot s gate bs tx/\YJs s gate tx)
\/exists end_arm key stop warmed fin,
reached Yfh gate Yjd warmed/\
evaluate(Yjd,warmed)=(None,fin) /\Yl end_arm=Yl fin/\
Ya warmed(strlit "daddr")key/\aligned 3 key/\w2n bs<=w2n key/\w2n key+24<=w2n stop/\
YaU warmed bs tx msg fence first(Yah owns key stop) /\
Yf7 warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaw warmed/\account_snapshot s warmed bs tx/\YJs s warmed tx/\Yd8e gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(YJy _ _ _ _ msg rv(proj1 M) (reached_root _ s)Msg Run)
as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(Yce s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaZ gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaZ(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(Yz5 s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydc gate child msg).
{ change(Ydc(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaU gate bs tx msg fence first owns)
by(change(YaU(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(YG8 gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)
as[(_&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog(conj Live(conj(YdZ s s gate bs tx Frame(Yjj s bs tx))_))))).
intros b len x _ _ _ _;change(memory(Yl gate)x=memory s x);now rewrite Frame. }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQb.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeFf gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKv gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yo in H;rewrite Ptr in H;injection H as<-;lia. }
assert(Linked:Yaw copied).
{ refine(Y5F gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Gate Gc hp stop Ptr Top ltac:(lia)Domain Byte _ Live).
intros x a X _ L;unfold Yo in X;rewrite Ptr in X;injection X as<-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
destruct(YiPj copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)
(YrN hp stop owns Al Room)Linked Tail)
as(warmed&fin&Site&Finish&Last&Addr&Tables&Before&Good&Snap&Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(Yci s gate copied bs tx
(YdZ s s gate bs tx Frame(Yjj s bs tx))_).
refine(YiPd gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Gate Ptr _
Domain Byte(fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:YJs s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold YB in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd))_)).
change(memory(Yl gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(Yn _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last)
(conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good(conj(Yci s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End QcTj.

Module QcTk.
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
Import QT8 QY Qa5 Qb8t Qabg Qas QoX QiH Qb8s Qkj QZ Qaq QcN QN QT.
Open Scope N_scope.

 
Theorem YiPl {F}(s t:state 64 F)hp stop bs tx old others rows peers outer:
YtA s hp bs tx old others ->
Yj s bs 32=panSem.Word(Yx outer) ->
Yj t bs 32=Yj s bs 32 ->
List.In outer old ->YaB s hp outer ->
(forall r,List.In r rows ->Yx r=Yx outer ->r=outer) ->
w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
Yb8(YZ outer)s t ->
(forall r,List.In r others ->Yau r=32 ->YaB s hp r ->
w2n(Yx r)<w2n tx ->List.In r peers/\Yb8(YZ r)s t) ->
YtA t stop bs tx rows peers.
Proof.
intros Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry bw Name.
rewrite Field,Slot in Name;injection Name as<-.
destruct(Prior _ Slot)as(Entries&Links).
split.
- refine(YeJf t _ _ _ _ _
(Y5I s t hp outer _ _ Ready Entries Dom Keep)).
intros v((q&J&Addr&Width&Good) &Low).
destruct(Carry q J Width Good ltac:(now rewrite Addr))as(Hit&Same).
split;[|exact Low].
exists q;refine(conj Hit(conj Addr(conj Width _))).
destruct Good as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(YfF s t hp stop _ _ _(table_lanes q)_ Contents Grow Key eq_refl Dom Byte Same).
- intros r J Eq;rewrite(Unique r J Eq).
destruct(Links outer I eq_refl)as[Zero|(pos&next&live&tag&slots&root&P&Linked)].
+left;unfold Yd6,Yj in*.
destruct Ready as(Base&Key&Stride&Contents).
destruct(Yha s hp _ _ _ _ Contents Base Stride(Yx outer)88
(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite<-Zero;apply(Keep(Yx outer)88);[left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+right;exists pos,next,live,tag,slots,root;split;[exact P|].
destruct Ready as(_&Key&_&_&Al&_).
exact(Yd78 s t outer pos next live tag slots root Al Key Dom Byte Keep Linked).
Qed.
End QcTk.

Module QcTl.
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
Import Qir QcM Qbm6 Qbld Qah QaX Qbe QcO QbB Qa4 QQ Qab QpL QN Qaq Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YiPm(head:S)lower(packet:word 64):Prop:=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<clock y ->
forall hp ws item next,Yo x hp ->YaC x ws item ->YaC y ws next ->
Y6W x y ws(Yx item) ->
w2n packet+96<=w2n hp/\YpA hp item next.
End QcTl.

Module Qs9.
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


 
Definition Ym8(bs arr tx packet:word 64)item:=
forall b len,YZ item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\w2n b+len<=w2n tx) \/w2n packet+96<=w2n b.

Lemma YiPn(s:S)h hp ws w item next:
YbU s h ws item ->YbU s hp w next ->next=item.
Proof.
intros(Key& (_&At) &_&_&B' &W' &S' &T') (K& (_&Slot) &_&_&B&W&St&T).
rewrite K in Key;injection Key as<-.
rewrite Slot in At;injection At as Same.
pose proof(YqK s h item
(conj B'(conj W'(conj S'(YJg _ _ _ _ _ _ T')))))as X.
pose proof(YqK s hp next
(conj B(conj W(conj St(YJg _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;exact(eq_sym Y).
Qed.

Lemma YiPo(bs arr tx packet hp:word 64)item next:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=w2n hp ->YpA hp item next ->
Ym8 bs arr tx packet item ->Ym8 bs arr tx packet next.
Proof.
intros L A B C D Step Old c k Seg.
assert(Block:YU bs(w2n arr+128-w2n bs)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YU;lia. }
assert(Tx:YU tx(w2n packet+96-w2n tx)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YU;lia. }
unfold YU in*;lia.
Qed.

Theorem YiPp(start sys head:S)lower bs arr tx packet:
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YdV start sys bs arr ->
(exists w q,YaC sys w q/\YbU head tx w q) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
exists ws item,YaC x ws item) ->
YiPm head lower packet ->
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<clock x ->
forall ws item,YaC x ws item ->Ym8 bs arr tx packet item.
Proof.
intros M L A B C(h&world&old&_&_&Witness&_&Layout)
(w0&q& (top&_&_&_&Base&First) &Second)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(YiPn head tx hp w0 w q next Second New).
pose proof(YiPn sys h top world w0 old q Witness First)as E;subst q.
intros c k Seg;destruct(Layout c k Seg)as[Low|[High _]];[now left|right;left].
exact(conj High(proj2(proj2(YkU head tx w0 old Base Second c k(or_intror Seg))))).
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
exact(YiPo bs arr tx packet hp item next L A B C Fit Carry(IH ws item Cache)).
+pose proof(YgxE a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qs9.

Module QCh.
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
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Lemma YiPq:keeps_key(strlit "ws")Ynj YoH=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.

Lemma YiPr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop)property:
Y7 s bs tx msg fence first owns ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yui s bs property ->Yui t bs property.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yhp s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
intros top other Bt Rt.
pose proof(YuE t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.

Theorem YiPs(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YoH s ->
Ya s(strlit "out")packet ->
evaluate(YoH,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Y7 s bs tx msg fence first owns ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YdV start s bs arr ->
(forall hp world item,Yo s hp ->YbU s hp world item ->
forall b len,YZ item b len ->~YB b len(packet+n2w 40)%w) ->
YdV start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h&world&item&Ptr&Work&Cache&Place&Gap)Apart.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Ytn hp).
{ unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRQ start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(Yis s t hp top world item Cache(proj1 Span)_ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws)(YoH,s)
(YP _ _(proj1 M)_ _ Site)YiPq _ t Done).
+intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YB in Cell;lia|].
apply Write;[unfold YB in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(YiPr s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition YiPt(start sys:state 64 HostMemory.HostMemory)bs arr:=
exists before mark packet,reached body sys Yfc before/\
Ya before(strlit "out")packet/\evaluate(Ybo,before)=(None,mark) /\
YdV start mark bs arr/\
forall hp world item,Yo mark hp ->YbU mark hp world item ->
forall b len,YZ item b len ->~YB b len(packet+n2w 40)%w.

Theorem YiPu(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->YPr sys fin rv bs pl rows n bo arr cell ->
YiPt start sys bs arr ->YdV start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&Ru&Out&Ev&Cache&Apart).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&
At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YF3 sys u before(YP _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys YoH mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(YhE _ _ _ _ Inc);exact Packet).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(YdV start(Yl fin)bs arr);rewrite RetFrame.
exact(YiPs start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Cache Apart).
Qed.
End QCh.

Module QGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL QcM Qs9 QpL Qc8v Qfy QeW QCh Qah Qbn9 Qm1 QaD0 QbO QU QT QJ QNh Qboe QzS Qco Qaf QY Qol Qa5 Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


 
Definition Ydz(arr:word 64):word 64:=n2w(w2n arr-48).

Lemma YiPv(arr:word 64):
48<=w2n arr ->w2n(Ydz arr)+176=w2n arr+128.
Proof.
intros A;unfold Ydz;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.

Lemma YiPw(s:state 64 HostMemory.HostMemory)ws item bs arr tx packet:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YaC s ws item ->Ycd s ws bs ->Ym8 bs arr tx packet item ->
Yg3 s ws bs(n2w 88) (Ydz arr) (YdG(Ydz arr)item)item/\
(forall b len,YdG(Ydz arr)item b len ->YU b len packet 96).
Proof.
intros L A B C(h&Ptr&_&_&Base&W&Slot&Size&Older&Ready)Place Bands.
pose proof(YiPv arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+change(w2n(n2w 88:word 64))with 88;lia.
+intros c k Seg.
pose proof(YIt s h item c k(YaQ s h item Ready)Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+exact(fun _ _ J=>J).
- intros c k(Seg&High);specialize(Bands c k Seg);unfold YU;lia.
Qed.

Lemma YiPx {F}(s t:state 64 F)ws bs pl msg X item:
YaC s ws item ->memaddrs t=memaddrs s ->be t=be s ->
Yb8 X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
Yg3 s ws bs pl msg X item ->Yg3 t ws bs pl msg X item.
Proof.
intros(hp&_&_&_&_&_&_&_&_&Ready)Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yrg s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(YfF s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(YIt s hp item b len(YaQ s hp item Ready)J)as Span.
destruct(Loc b len J)as[(P&E)|A].
+unfold YB in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem YiPy(start sys before mark:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log builder msg fence first packet:
code sys=Yi ->YdV start sys bs arr ->
reached body sys Yfc before ->
Ya before(strlit "out")packet ->evaluate(Ybo,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=dimword 64 ->
YkB before bs pl rows n bo arr tx log builder msg fence first ->
(forall w q,YaC before w q ->Ym8 bs arr tx packet q) ->
(forall ws item,YaC before ws item ->Ycd before ws bs ->
Ym8 bs arr tx packet item ->Ya9 start ws ->
forall build mid,reached Ybo before YbN build ->
Yl build=Yl before ->evaluate(YbN,build)=(None,mid) ->
exists next,Yg3 mid ws bs(n2w 88) (Ydz arr)
(fun p k=>YU p k packet 96)next/\
forall en z ret,reached Ybo before(Yh guestFn_merge_tx_into_block)en ->
Yl en=Yl mid ->
evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
Yl mark=Yl z ->clock mark=clock z ->
exists w hp old others region,
region(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->region c k) /\
Yb8 region en z/\Yl w=Yl z/\Yhz w hp region bs tx arr old others) ->
YiPt start sys bs arr.
Proof.
intros M(_&world&q&_&Work& (Name&_) &_)At Out Inc L A B C End
(ws&item&_&Place&Cache&_)Layout Merge.
pose proof Cache as(_&_&_&_&_&Key&_).
rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as<-.
assert(Visit:reached body sys YoH mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(Y3P before mark(YP _ _ M _ _ At)Inc)
as(build&mid&en&z&ret&Br&Run&Fb&Er&Fe&Done&Fz&Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next&Data&Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db&_&Bb&_).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal(@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal(@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_&_&_&_&_&_&_&Gap).
pose proof(Ywx mid world bs(n2w 88) (Ydz arr)_(YdG(Ydz arr)next)
next Data(fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w&hp&old&others&region&Early&Late&Keep&Fw&Top).
assert(Frame:Yb8 region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D&_&E&_).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(YhdG start mid mark w bs(n2w 88) (Ydz arr)tx arr hp old others region world next packet
Min ltac:(rewrite YiPv by lia;lia)ltac:(lia)End Work W
Next
Gap Early Late(eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte))Frame(eq_trans Fw(eq_sym Fz))Top).
Qed.
End QGv.

Module QcTm.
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
Import QT8 QcTk QY Qas Qb8s Qvw QaI QtW Qc4x QtN Qcj Qb9 Qkj QGv Qw7 Qc8d QQ QG QJ QvW Qee Qac Qa5 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YiPz {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old others prior:
Yhz s hp(fun b n=>owns b n \/YdB prior b n)bs tx arr old others ->
owns bs 80 ->owns tx 72 ->
(forall r,List.In r prior ->YaB s hp r/\Yav owns r/\Yav(YB2 bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yav(YZ r)q) ->
exists peers,Yhz s hp owns bs tx arr old peers/\
(forall r,List.In r others ->List.In r peers) /\
(forall r,List.In r prior ->Yau r=32 ->List.In r peers).
Proof.
intros(H&A&Max&Bs&Ts&Old&Fresh&Ready&Group&ND&Gap&Bounds&K&L&T&_)OB OT Good Pair.
destruct(YhW0 s hp owns(old++others)prior Group ND
(fun r I _=>conj(YaQ s hp r(proj1(Good r I)))(proj1(proj2(Good r I))))Pair)
as(xs&All&Unique&Sub&Cover).
exists(others++xs);split.
- unfold Yhz;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _(conj Ready(conj All(conj Unique _)))))))))).
+intros spec I;destruct(Fresh spec I)as(q&J&Row).
exists q;split;[apply in_or_app;now left|exact Row].
+split.
*intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r(proj1(Sub r J))))) ].
*exact(conj(fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q&J&Eq&_).
assert(Same:q=r).
{ exact(Ya7 s hp hp q r
(YaQ s hp q(proj1(Good q(proj1(Sub q J)))))
(YaQ s hp r(proj1(Good r I)))Eq). }
subst q;apply in_or_app;now right.
Qed.

Import QaQ Qc54 Qb8s Qkj Qc8d QGv.
Theorem YiQ0 {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:
let region:=merge_protected bs tx(YdG(Ydz arr)next)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhz s hp region bs tx arr old others ->
Yix s tx hp0 outer sources ->
(forall v,Yf1 sources v ->Y06 others v) ->
YtA s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
YbY s tx ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->R c k) /\
Yb8 R s z/\Yl w=Yl z/\Yhz w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields(Build_record_table 32 20 24 8) (Yx outer)
ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(Yhc3 initial s z ret hp region bs tx arr old others hp0 outer sources
M At Top Directory Members Prior Floor ltac:(lia)Run)as(Keep&w&h&rows&peers&Frame&Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.

Theorem YiQ1 {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next(prev:state 64 F)h0 previous prior br:
let region:=merge_protected bs tx(YdG(Ydz arr)next)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhz s hp(fun b n=>region b n \/YdB prior b n)bs tx arr old others ->
Yix s tx hp0 outer sources ->
(forall v,Yf1 sources v ->Y06 others v) ->
YtA prev h0 bs tx previous prior ->
Yj prev bs 32=panSem.Word(Yx br) ->Yj s bs 32=Yj prev bs 32 ->
List.In br previous ->YaB prev h0 br ->
(forall r,List.In r old ->Yx r=Yx br ->r=br) ->
w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->
Yb8(YZ br)prev s ->
(forall r,List.In r prior ->YaB prev h0 r/\Yb8(YZ r)prev s/\
Yav region r/\Yav(YB2 bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yav(YZ r)q) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
YbY s tx ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->R c k) /\
Yb8 R s z/\Yl w=Yl z/\Yhz w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->YaB s hp r/\Yav region r/\Yav(YB2 bs arr)r).
{ intros r J;destruct(Carry r J)as((Base&Key&Stride&Contents) &Same&Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(YfF prev s h0 hp _ _ _(table_lanes r)_ Contents Grow Key eq_refl Dom Byte Same). }
destruct(YiPz s hp region bs tx arr old others prior Top
(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Good Pair)
as(peers&Final&New&Old).
refine(YiQ0 initial s z ret hp bs tx arr old peers hp0 outer sources next
M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q&J&E);exists q;exact(conj(New q J)E).
- refine(YiPl prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End QcTm.

Module QUz.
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
Import QT8 QY Qas Qb8s QaH Qbf Qmn Qnq Qvw QaQ QOA Qb8A QaI.
Open Scope N_scope.

 
Definition YzM {F}(s:state 64 F)bs v:=
exists tab nodes next(i:word 64),Yj s bs 32=panSem.Word tab/\
Yan s tab 40 nodes/\Yan s tab 64 next/\
0<w2n i<w2n next/\Yfq s nodes i 24(n2w 20*n2w 8)%w/\Yfq s nodes i 8 v.

Lemma YiQ2(P:table_instance->Prop) (xs:list table_instance):
exists ys,forall q,List.In q ys<->List.In q xs/\P q.
Proof.
induction xs as[|r xs(ys&Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+exists(r::ys);intros q;cbn;rewrite Y;split.
*intros[<-|[I Q]];auto.
*intros([E|I] &Q);auto.
+exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] &Q);[contradiction|auto].
Qed.

Theorem YiQ3 {F}(s:state 64 F)hp owns bs tx arr old others later:
Yhz s hp owns bs tx arr old others ->
YtA s hp bs later old others ->
exists prior,YtA s hp bs later old prior/\
(forall q,List.In q prior ->List.In q others/\Yau q=32/\
YaB s hp q/\YzM s bs(Yx q)) /\
(forall q,List.In q prior ->Yav owns q/\Yav(YB2 bs arr)q) /\
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yav(YZ r)q).
Proof.
intros(_&_&_&_&_&_&_&_&Group&_&Gap&_)Prior.
destruct(YiQ2(fun q=>Yau q=32/\YaB s hp q/\
YzM s bs(Yx q))others)as(prior&Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes&next&Ns&Nx&Targets) &Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q&I&Addr&Width&Ready) &Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r(in_or_app _ _ _(or_intror(proj1 J)))
(in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End QUz.

Module QcTn.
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
Import QT8 QcTk QcTm QUz QOA QaQ Qaq QY Qas Qb8s Qvw QaI QtW Qc4x QtN Qcj Qb9 Qkj QGv Qw7 Qc8d QQ QG QJ QvW Qee Qac Qa5 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Theorem YiQ4 {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next
(prev:state 64 F)h0 previous prior oldTx oldOwn:
let region:=merge_protected bs tx(YdG(Ydz arr)next)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhz prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
YtA prev h0 bs tx previous prior ->
Yj s bs 32=Yj prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yx br) ->
Yb8(YZ br)prev s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB prev h0 q ->
YzM prev bs(Yx q) ->
Yb8(YZ q)prev s/\Yav(YdG(Ydz arr)next)q) ->
(forall targets,(forall q,List.In q targets ->List.In q prior/\Yau q=32/\
YaB prev h0 q/\YzM prev bs(Yx q)) ->
exists hp old others,Yhz s hp(fun b n=>region b n \/YdB targets b n)bs tx arr old others/\
(forall v,Yf1 sources v ->Y06 others v)) ->
Yix s tx hp0 outer sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
YbY s tx ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->R c k) /\
Yb8 R s z/\Yl w=Yl z/\Yhz w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(YiQ3 prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)
as(xs&Pr&Sub&Avoid&Pair).
destruct(Group xs Sub)as(hp&old&others&Top&Members).
pose proof Prev as(_&_&_&_&_&Rows&_&R&_&_&_&_&_&_&_&OB&_).
destruct(YAU _ _ _ Rows(Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br&I& (_&Slot) &_).
change(Yj prev bs 32=panSem.Word(Yx br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_&_&_&_&_&_&_&Fresh&_&_&_&Bounds&_&_&_&_&OT).
destruct(Bounds tx 72 OT)as(_&_&End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(YiQ1 initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br
M At Top Directory Members Pr Slot Field I(R br I)_ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(Ya7 s hp hp r br(YaQ s hp r(Fresh r J))
(YaQ s hp br _)Eq).
destruct(R br I)as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(YfF prev s h0 hp _ _ _(table_lanes br)_ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ&Width&Ready&Target).
destruct(Targets q InQ Width Ready Target)as(Same&High).
destruct(Avoid q J)as(Low&Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k[[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]]Seg.
+exact(Low bs 80 c k OB Seg).
+destruct Ready as(Base&Key&Stride&Contents).
destruct(Yha prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_&_&Bound).
right;lia.
+exact(Low _ _ c k Prefix Seg).
+exact(High _ _ c k Hi Seg).
Qed.
End QcTn.

Module Q3m.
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
Import QaA Qfn Qbd Qar QA0 QY QT QNG QbG QFX QtN Qbo9 Qc8d QOA Qvw Qbb Qb9 QAB QBh QeH Qjz QaI QaR QN QR8 Qas Qaz Qvo Qy6 QtW Qb8s QsX Qad Qee Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc8r QT8 QcTk QcTm QUz QOA QaQ Qaq QY Qas Qb8s Qvw QaI QtW Qc4x QtN Qcj Qb9 Qkj QGv Qw7 Qc8d QQ QG QJ QvW Qee Qac Qa5 QN QT QcTn Qb8A.

 
Definition YiQ5(h:word 64)previous(oldOwn:word 64->N->Prop)b k:=
w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous/\YZ r b k.

Lemma YiQ6 {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:
Yhz prev h oldOwn bs oldTx arr previous prior ->
List.In q prior ->YaB prev h q ->
Yav(YiQ5 h previous oldOwn)q.
Proof.
intros(_&_&_&_&_&_&_&_&Group&ND&_)J Ready b n c k[Late|[Own|(r&I&Seg)]]S.
- destruct Ready as(Base&Key&Stride&Contents).
destruct(Yha prev h _ _ _ _ Contents Base Stride c k S)as(_&_&End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r(in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I))
(fun Eq=>Yf2T previous prior r q ND I J(eq_sym Eq))b n c k Seg S).
Qed.

Theorem YiQ7 {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next
(prev:state 64 F)h0 previous prior oldTx oldOwn:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhz prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
YtA prev h0 bs tx previous prior ->
Yj s bs 32=Yj prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yx br) ->
Yb8(YZ br)prev s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB prev h0 q ->
YzM prev bs(Yx q) ->
Yb8(YZ q)prev s) ->
(forall q,List.In q prior ->YaB prev h0 q ->
Yav(YdG(Ydz arr)next)q) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->
forall b k,YZ r b k ->YiQ5 h0 previous oldOwn b k) ->
Yix s tx hp0 outer sources ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X s dir packet) ->
Ydm s bs tx buf arr msg owns X ->
YqQ start s bs tx sources ->
YlL s bs bo buf(YdB sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ye0 s bs arr ->YbY s tx ->
Yic s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) ->
Y7 s bs tx msg fence first(YdG(Ydz arr)next) ->
(forall r,List.In r sources ->Yau r=32 ->Yav(YdG(Ydz arr)next)r) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->R c k) /\
Yb8 R s z/\Yl w=Yl z/\Yhz w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(YiQ4 initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(Yhd2 start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
(YdG(Ydz arr)next)(YdB targets)
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+intros b k(q&J&W&Seg).
destruct(Pick q J)as(_&_& (Base&Key&Stride&Contents) &_).
destruct(Yha prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A&B&C);lia.
+intros h old O D r I b k c l(q&J&W&Seg)S.
destruct(Pick q J)as(InQ&_&Ready&_).
destruct(YiQ6 prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k
(Blocks h old O D r I c l S)Seg)as[A|B];[now right|now left].
Qed.
End Q3m.

Module QOw.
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
Import Qbd QY QOA Qbb QDA QAB QV4 QN QR8 Qas QboA QaQ Qcj Qkj Qdr QBg Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YiQ8 {F}(z sys:state 64 F)bs tx h rows:
List.Forall2(YaR z bs)(block_rows++[YaF])rows ->
(forall r,List.In r rows ->YaB z h r) ->
(forall i,i<=72 ->Yj sys bs i=Yj z bs i) ->
(forall r,List.In r rows ->Yb8(YZ r)z sys) ->
account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(Yh23 spec J);lia]|].
destruct(YAU _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))
as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YFJ origin z hp h r q
(YaQ origin hp r R)
(YaQ z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YAU _ _ _ Rows YaF ltac:(apply in_or_app;right;now left))
as(q&I& (_&Field) &_).
change(Yj z bs 72=panSem.Word(Yx q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(YFJ z sys h hp q r
(YaQ z h q(Ready q I))
R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaQ z h q(Ready q I))Field b len Seg Early).
Qed.

Lemma Y6z {F}(z t:state 64 F)bs tx h rows:
List.Forall2(YaR z bs)(block_rows++[YaF])rows ->
(forall r,List.In r rows ->YaB z h r) ->
account_snapshot z t bs tx ->
forall hp old,List.Forall2(YaR t bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB t hp r) ->forall r,List.In r old ->
forall b k,YZ r b k ->w2n b<w2n tx ->
exists r0,List.In r0 rows/\YZ r0 b k.
Proof.
intros Rows Ready(Snap&Mark)hp old Final End r I b k Seg Early.
destruct(YhTC _ _ _ _ Final I)as(spec&J& (_&Slot) &_).
destruct(YAU _ _ _ Rows spec J)as(q&Q& (_&Name) &_).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q(Ready q Q)Name(fun _ _ _ _ _=>eq_refl))as(Same&Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(YFJ z t h hp q r(YaQ z h q(Ready q Q))
(YaQ t hp r(End r I))E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark(fun c len=>exists r0,List.In r0 rows/\YZ r0 c len)
_ hp r(YaQ t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(Yj z bs 72=panSem.Word(Yx q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(Ya7 z h ht q u
(YaQ z h q(Ready q Q))U Addr).
subst u;exists q;auto.
Qed.
End QOw.

Module Qsl.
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

Import QcM Qbd Qvw Qbb Q3m Qv3 QOw Qdr QN Qas Qa5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition target_clear(sys:S)bs tx arr q:=
(forall c len,YZ q c len ->
w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\
Yav(YB2 bs arr)q/\
(exists w prev,YaC sys w prev/\Yav(YZ prev)q) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(YaR u bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB u hp r) ->
forall r,List.In r old ->Yav(YZ r)q).

Theorem YSl(z sys:S)h oldOwn bs oldTx arr previous prior tx w prev q:
Yhz z h oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->
YaC sys w prev ->(forall b k,YyV bs prev b k ->oldOwn b k) ->
w2n h<=w2n tx ->account_snapshot z sys bs tx ->
List.In q prior ->YaB z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_&_&Gap&_).
pose proof(YiQ6 z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,YZ q c len ->
w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base&_&Stride&Contents).
destruct(Yha z h _ _ _ _ Contents Base Stride c len Seg)as(Beg&Size&Fit).
destruct(Away _ _ c len(or_intror(or_introl Prefix))Seg)as[A|B];
change(w2n(n2w 88:word 64))with 88 in*;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
+exact(Away b k c len(or_intror(or_introl(More b k(conj Piece High))))Seg).
+left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6z z u bs tx h previous Rows Ready
(Yci z sys u bs tx Seed Step)hp old O D r J b k Piece Early).
Qed.
End Qsl.

Module QcTo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb Qez QT QNG QU QQ QEU QEY Qsl Qdr QN QR8 Qas Qaz Qkj Qad Qee Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PriorInner.
Context(sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended:= (fun b len=>extra b len \/YZ q b len).

Lemma target_mark_layout(s:S):
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->
YbY s tx ->
Ycx bs pl rows count bo arr tx log buf extra s ->
Ycx bs pl rows count bo arr tx log buf extended s.
Proof.
intros(Span&_&_&Block)Snap Tx(Active&Bounds&Apart).
split;[exact Active|split].
- intros hp Ptr b len[E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Range).
destruct Active as(h&old&fresh&H&_&_&_&Fit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1(Range bs 80(or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L&K&F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k[E|Seg]Piece.
+exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+apply in_app_or in I as[J|J].
*assert(Ready:forall r,List.In r old ->YaB s hp r)
by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhTC _ _ _ _ Fresh J)as(spec&Member& (_&Slot) &_).
pose proof(Tx spec(Yx item)Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(YtS s hp item c k
(YaQ s hp item Ready)Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.


Context(cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).






End PriorInner.
End QcTo.

Module QcTp.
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
Import QgG QbV Qez QnS QT QU Qan Qaj QQ QcB QEU Q76 Q2d Q28 QQK Qrr QEY Qab Qai QJ Qac Qsl QgE QcTo Qdr Qfd QgB Qaa QN Qaq Qas QG Qaz Qkj Qee.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import lemmas.

Local Abbreviation YrO:= (Yh guestFn_get_code).

Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
Ycx bs pl rows n bo arr tx log buf
(YmN(Yo5 bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->YbY s tx ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yb8(YZ q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=YmN(Yo5 bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/YZ q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span&Gap&_).
assert(Q:query_owned wide addr).
{ destruct(YejG(Yo5 bs pl rows n bo arr tx log buf)addr Al Fit)as(F&Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0&len&R&C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
wide nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)
Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b0 len[[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia)Cell Buf ltac:(lia)U P
Full
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan)Q eq_refl Get TimeMid)as(Layout&Catalog&Keep).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Final.
pose proof(Yn _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(Yo0 input ctxt s0 k out YrO code_entry D Out Hit)as(block&NameB&KeyB).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as<-.
pose proof(Yva input ctxt s0 k out YrO code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide(YE bs)64)by(left;left;split;[apply active_key_region|lia]).
destruct(Yemm bs pl rows n bo arr tx log buf wide code_entry post v
(path_mapped _ _ _ _ Mo Hit)Layout Own KeyB ltac:(lia)ltac:(lia)CodeRun)as(_&Words).
intros c len x Seg CellX.
change(memory(Yl t)x=memory s x);rewrite Final.
refine(eq_trans(Words c len x(or_intror Seg)CellX _) (Keep c len x(or_intror Seg)CellX)).
destruct(Gap(YE bs) (Yc6(YE bs)arr)c len
(conj eq_refl eq_refl)Seg);unfold Yc6 in*;unfold YB in CellX;lia.
Qed.
End QcTp.

Module QcTq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb2 Qbd Qar Qez QY QT QU QZ Qcl Qb2u QQ Qbb QEU Qbs Qb9 QDA QcTe QBg Qdr QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qcj Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydi(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma YiQ9(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycx bs pl rows count bo arr tx log buf extra s ->Yaw s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YcY s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact(YaQ s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Ycy key(record_key_size row)a ->exists b len,combined b len/\YB b len a)
by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaP s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya7 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya7 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YeoJ s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,combined b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->
forall b len x,YZ q b len ->YB b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybe s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->Yj t bs i=Yj s bs i).
{ intros i Low;unfold Yj;apply(W bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(Yj s bs 72=Word tab)in Slot.
assert(SlotI:Yj s bs 72=Word(Yx item))by congruence.
split.
+refine(YiP9 s t bs tx hp old fresh[]Block Tx Ready _ End _).
*now rewrite app_nil_r.
*intros b len x[(-> & ->)|[(-> & ->)|(q&I&Ne&_&Seg)]]Cell.
-- exact(W bs 80 x(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x(or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(Yx item=theWord(Yj s bs 72));now rewrite SlotI.
+refine(YiP2 s t bs tx hp stop item(YdA item a) (proj1 Live)SlotI(proj1 New)_ ltac:(lia)eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y25 s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(Ybl _ _ _ _ _ Tx Member)as(xs&r&ys&EF& ((_&Sl) &_)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(Ya7 s hp hp item r(proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End QcTq.

Module QcTr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qeb QgG Qgd QcRx Qb2 QbV Qar Qez QnS Qau3 QY QT QU QZ Qaj QQ Qbc QEU Q2d Q28 QQK Qrr Qab QJ Qac QcTq QcTe Qdr Qaa QN Qaq Qas QG Qaz QaQ Qad Qbt QaW Qcj Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Local Abbreviation body:=(Yh guestFn_get_code).

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycx bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma YiQA(s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
Yaw s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,extra b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YB;rewrite(Yns addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

refine(YdZ s fin t bs tx Exit
(Yci s en fin bs tx(YdZ s s en bs tx Entry(Yjj s bs tx))_)).
exact(YiQ9 bs pl rows n bo arr tx log buf extra en fin false row(Yx item)addr(n2w 1)rv
Le(Yce s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.

Lemma YiQB(s t:state 64 F):
layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n addr)52 ->
account_snapshot s t bs tx.
Proof.
intros((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_&Gr&_) &_)Low Bound D B Around.
refine(Y25 s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Around;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh&Away).
split;[exact(YaQ s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len(QgG.active_key_region _ _ _ _ _ _ _ _ _)Seg)as[L|R];unfold YB in Cell;lia.
Qed.

Theorem YiQC(s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yaw s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(YeDU s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- exact(YiQB s t Layout Low Bound Dom Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(Yemk s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(Yeml bs pl rows n bo arr tx log buf extra u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark)as(Lm&_).
refine(Yci s u t bs tx(YiQB s u Layout Low Bound Dom Byte Around)
(Yci u mid t bs tx _
(YiQB mid t Lm Low Bound Df Bf(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(YiQA u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h&_&_&H&_) &_).
assert(Hu:Yo u h)by(unfold Yo;now rewrite Gl).
refine(YiLu s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Theorem YiQD input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yaw s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(Yo0 input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yva input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
refine(YiQC bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End QcTr.

Module QcTs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qauv Qez Qar Qtc QaA QcW Qas Qeb Qno Qbt Qcl Qbs QaW Qbb QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qad Qb2 Qaq.

Local Opaque evaluate Yi guestAst.

Import Qav7 Qcw QiL QaB QcF QoK Qd2 Qwm Qcj QfZ Qgm QiM QaW QaO QEY QCQ Qb1 Qdc Qa5 QbA Qae QZ.


Import QEU Qb2v Qct.

Import Qee QlF Qg6 Qcp Qgd QcTq Qdr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydi(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt:= (Ycx bs pl rows count bo arr tx log buf extra).
Lemma YiQE(s t:state 64 F)addr ret:
mapped s ->Lyt s ->Yaw s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))
by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).

assert(Le:Yaw ent)by exact(Yce s ent En Links).
refine(YdZ s fin t bs tx Exit
(Yci s ent fin bs tx(YdZ s s ent bs tx En(Yjj s bs tx))_)).
exact(YiQ9 bs pl rows count bo arr tx log buf extra ent fin true YaF(Yx item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body).
Qed.
Lemma YiQF(s t:state 64 F)addr:
mapped s ->Lyt s ->Yaw s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))
by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).

assert(Le:Yaw ent)by exact(Yce s ent En Links).
refine(YdZ s fin t bs tx Exit
(Yci s ent fin bs tx(YdZ s s ent bs tx En(Yjj s bs tx))_)).
exact(YiQ9 bs pl rows count bo arr tx log buf extra ent fin false row(Yx item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End QcTs.

Module QcTt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import Qgd QcQD Qar Qez QT Qah QU Qan Qaj QQ QcB QEU QGJ QEY Qav7 Qab Qai Qaf QJ Qac QcTs QcTf Qdr Qaa QN QG Qaz Qct Qf7 Qgg Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YiQG input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yaw t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=Ycx bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\Yaw u/\account_snapshot s u bs tx)
_ _ _ s t addr rv Ms(conj L(conj C(conj Links(Yjj s bs tx))))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W&Snap);split.
+change(Lyt(Yl v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Yce u v Frame W)(YdZ s u v bs tx Frame Snap)).
- intros u v key Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YeoM bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(Yci s u v bs tx Snap(YiQF bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YeoL bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(Yci s u v bs tx Snap(YiQE bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here(Lu&Cu&Live&Snap)Body Time.
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehC Here));exact Nib. }
destruct(YiIH input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
refine(conj Lv(conj Cv(conj(W Live)(Yci s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp&old&fresh&Ptr&_&Hi&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YiPe u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp(proj1 Lu)Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte _).
intros x Low End;apply(YjQ u v x r(YP _ _(proj1 Ms)_ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D(Yn _ _ _ _ _ _ At Here)
Ptr Hi End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End QcTt.

Module QcTu.
Import QcTf QcTt Qdr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Import QGJ Qs7 Qqd Qfd Qbp QDG Qau QT QgB QaB QbV QbL.
Local Abbreviation account:= (Yh guestFn_get_account).

Import QcQD Qgd Qct.
Theorem YiQH input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yaw t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycx bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YvS in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiQG input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Yce s en eq_refl Links)Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved&Snap).
pose proof(Yce z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\
Yaw mid/\account_snapshot b mid bs tx).
{ destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(Yjj b bs tx))))].
assert(E:reached QG.entry_call start Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(YZA b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].

split.
2:{ exact(YiPd b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte(fun a _=>Keep a)). }
refine(Y5F b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top
(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W&More);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
refine(conj Lt(conj Ct(conj(Yce mid t Result W)_))).
exact(YdZ s mid t bs tx Result
(Yci s b mid bs tx
(YdZ s z b bs tx eq_refl
(Yci s en z bs tx(YdZ s s en bs tx eq_refl(Yjj s bs tx))Snap))More)).
Qed.
End QcTu.

Module QcTv.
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
Import Qb1 QcQE QcRy Qgd QbV Qar Qez QT QU Qan Qaj QQ QcB QEU Q28 QQK Qab Qai QJ Qfd QgB Qaa QN Qaq QG Qaz Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import lemmas.

Local Abbreviation YrO:= (Yh guestFn_get_code).

 
Lemma YiQI {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->
Ycx bs pl rows n bo arr tx log buf
(YmN(Yo5 bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(Yemi s bs pl rows n bo arr tx log buf Group)as(_&Size&Apart).
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&_).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len[Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr G q I b len c k[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity)Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in*;unfold YU;lia.
Qed.

Theorem YiQJ input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
Ycx bs pl rows n bo arr tx log buf
(YmN(Yo5 bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yaw t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=YmN(Yo5 bs pl rows n bo arr tx log buf)addr).
destruct(YiIJ input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)
Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Yce s account_entry eq_refl Seen)
(YejG _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Final.
apply(Yce post t Final).
exact(YiLx input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out(Yn _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun
(Yce mid code_entry eq_refl Links)).
Qed.

Theorem YiQK input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yaw t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YiQJ input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site(YiQI s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QcTv.

Module QcTw.
Import QcTr QcTu QcTv Qdr.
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
Import Qb1 QcQE QcRy Qgd QbV Qar Qez QT QU Qan Qaj QQ QcB QEU Q28 QQK Qab Qai QJ Qfd QgB Qaa QN Qaq QG Qaz Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import lemmas.

Local Abbreviation YrO:= (Yh guestFn_get_code).

Theorem YiQL input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
Ycx bs pl rows n bo arr tx log buf
(YmN(Yo5 bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=YmN(Yo5 bs pl rows n bo arr tx log buf)addr).
destruct(YiQH input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)
Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Yce s account_entry eq_refl Seen)
(YejG _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links&Snap).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Final.
refine(YdZ s post t bs tx Final
(Yci s code_entry post bs tx
(YdZ s mid code_entry bs tx eq_refl
(Yci s account_entry mid bs tx
(YdZ s s account_entry bs tx eq_refl(Yjj s bs tx))Snap))_)).
exact(YiQD input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out(Yn _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun
(Yce mid code_entry eq_refl Links)).
Qed.

Theorem YiQM input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YiQL input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site(YiQI s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QcTw.

Module QcTx.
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
Import QaA Qar QacS QEU Q28 QQK QcW Qaq Qad Qcj.
Open Scope N_scope.

 
Lemma YiQN {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
(exists b len,owns b len/\w2n b<=w2n addr/\w2n addr+24<=w2n b+len) ->
Ycx bs pl rows n bo arr tx log buf
(YmN(Yo5 bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group(b&len&Own&L&R).
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Group)as G.
destruct(Yemi s bs pl rows n bo arr tx log buf G)as(_&Size&Apart).
destruct Group as(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Rows&_&Bounds).
destruct(Bounds b len Own)as(Lo&_&Hi).
split;[exact G|split].
- intros hp H c k[Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+assert(E:old=os).
{ refine(YuE s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(YuE s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q(in_or_app _ _ _(or_introl I)))b len x y Own Seg)as[A|A];unfold YU;lia.
Qed.
End QcTx.

Module QcTy.
Import HostMemory.
Import QcTp Qsl Qkj Qas Q5S Qdr QcTw.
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
Import QaA Qgd QbV Qar QT QU QVW QacF QbG Qan Qaj QQ Qa8 Quw QEY Qab Qai Qf8 Qac4 QJ QaV Qac QcTv QcTx Qaa QN QG QBJ Qaz QavD Qct Qtc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

Definition target_step(sys s t:state 64 HostMemory.HostMemory)bs tx arr:=
account_snapshot s t bs tx/\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->Yb8(YZ q)s t).

Lemma target_step_trans sys s u t bs tx arr:
target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros(A&L)(B&R);split;[exact(Yci s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R(Yci sys s u bs tx Seed A)q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.

Lemma target_step_frame sys s u t bs tx arr:
Yl t=Yl u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E(Snap&Carry);split;[exact(YdZ s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(Yl t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.

Lemma target_step_earlier sys s t bs tx arr:
88<=w2n bs ->account_snapshot s t bs tx ->YJs s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L&Size&End).
exact(Prior b len x ltac:(lia)Size End Cell).
Qed.

Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yah base key stop in
YsS bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->Yaw warmed ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\
evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YsS bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\
Yaw post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)
as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrN key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YD1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(YeGa input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done&_).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry)))as Hit.
destruct(YEf input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(YiQN ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YiQJ input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yce warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YiQL input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yce warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
Clear(YdZ sys warmed ex bs tx eq_refl Seed)
(proj1(Yce warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(YdZ warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl
(Yci warmed ex ef bs tx
(YdZ warmed warmed ex bs tx eq_refl(Yjj warmed bs tx))Snap)). }
2:{ exact(Yce ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YD1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QcTy.

Module QcTz.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QZ Qb9 QcW QN Qas QaQ Qad Qa5 Qee Qbt QaW QeP Qcp Qcj Qct.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma YiQO {F}(s t:state 64 F)bs tx msg fence first owns:
YaU s bs tx msg fence first owns ->
YaU t bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_)Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Same).
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r,
(base=tx/\List.In spec tx_rows \/base=bs/\spec=YaF) ->
Yj s base(record_offset spec)=Word(Yx r) ->YaP s hp r ->
YaP t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yx item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybl s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya7 s hp hp item r(YaQ s hp item Ready)(proj1 Tr));congruence).
subst item;apply(Yep s t hp r Tr Dom Byte).
intros x len a Seg(Lo&Hi).
destruct Ready as(Base&Width&Stride&Contents).
pose proof(Yha _ _ _ _ _ _ Contents Base Stride x len Seg)as(_&_&Cap).
destruct(Apart fence(w2n first-w2n fence)x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YhD s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists hp,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Keep;[exact Val| |]].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaF q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
End QcTz.

Module QcU0.
Import Q5S Qdr QcTe QZ Qbj Qcj Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qar QavL QY QbZ Qa3 QacC QZX QacU QZ Qap QQ Qai Qf8 Qaf Qac4 QJ QcTz QcW QN QG Qct Qtc.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdS child.
Hypothesis Fr:YH child.
Hypothesis Link:Yj en child 112=Word msg.

Local Lemma YiQP(s t:state 64 F)p res depth:
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")depth)p=true ->
reached YaI en p s ->
YaU s bs tx msg fence first owns ->
YaU t bs tx msg fence first owns ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
Yaw s ->Yaw t/\account_snapshot s t bs tx/\YJs s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
pose proof(YbG(strlit "heap_ptr")_(Ybx(strlit "heap_ptr")depth)p Check s t _
(YP _ _(proj1 M)_ _ At)Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(YiQO s t bs tx msg fence first owns G New(Cover _ _(or_intror(conj eq_refl eq_refl)))EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Max;unfold YB in Cell;apply OutsideWords;lia. }
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_&_&Bl&_&_&Gr&_).
change(w2n h<=scratchStart)in Max.
refine(Y25 s t bs tx h os Domain Byte Bl _ _).
+intros i J;unfold Yj;apply OutsideWords;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R&Away).
pose proof(YaQ s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base&_&Str&Rep).
destruct(YcA s h _ _ _ _ Rep Base Str b len Seg)as(_&_&End0).
destruct(Away fence(w2n first-w2n fence)b len(Cover _ _(or_intror(conj eq_refl eq_refl)))Seg);
unfold YB in Cell;apply OutsideWords;lia.
Qed.
Theorem YiQQ(s t:state 64 F):
reached YaI en Yn2 s ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yn2,s)=(None,t) ->
Yaw s ->YaU t bs tx msg fence first owns/\
Yf7 t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw t/\account_snapshot s t bs tx/\YJs s t tx.
Proof.
intros At G Bound Run Links.
destruct(YeGk en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New&C).
split;[exact New|split;[exact C|]].
refine(YiQP s t Yn2 _ 0 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem YiQR(start s t:state 64 F)lower rv:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->
reached YaI en Yfz s ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yaw s ->YaU t bs tx msg fence first owns/\
Yf7 t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw t/\account_snapshot s t bs tx/\YJs s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(YeGl en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New&C).
split;[exact New|split;[exact C|]].
refine(YiQP s t Yfz _ 6 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Low Outside _.
exact(YRH start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QcU0.

Module QcU1.
Import Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QaA Qgd QbV Qar QY QT QbZ Qks QU QZX Qau QbG Qan Qap Qaj QaH QQ Qa8 Qab Qai Qbn Qjs Qf8 Q5q QJ QaV Qac QcTj QcTy QcU0 QcW Qaa QN QG Qaz QavE Qct Qtc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Ywi post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Ya post(strlit "msg")msg ->Ydc post child msg ->
YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yf7 post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yan post msg 152 first ->YaU post bs tx msg fence first base ->Yaw post ->
evaluate(Ywi,post)=(Ydt false rv,resumed) ->
Yaw ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YiPk post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate&last&Gate&Exit&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaI dispatch Yfz s ->
YaU s bs tx msg fence first base ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),last) ->
Yaw s ->target_step sys post s bs tx arr ->Yaw ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(YiQR dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Yce last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)|
(end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(Yn _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)
as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YiQQ dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Yce tail end_arm Frame Held)|exact EndSnap].
+change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAL tail bs tx msg fence first owns base Cover AfterTables).
+exact(Yz5 tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QcU1.

Module QcU2.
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
Import QavA QEY QavC Qtc QSJ Qez QaA Qa8 QYN Qf8 QacS Qar Qaz QbV Qaj Qan Qfd QgB Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa QavD QcSv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YrO:=(Yh guestFn_get_code).

 
Theorem YiQS input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->
reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->
YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
(forall a,Ykt dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YsS bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YD1 HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YeGW input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yn8 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeGZ input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(YiNU input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(Yz5 post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcU2.

Module QcU3.
Import HostMemory.
Import QcTp Qsl Qkj Qas Q5S Qdr QcTw.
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
Import QaA Qgd QbV Qar QT QU QVW QacF QbG Qan Qaj QQ Qa8 Quw QEY Qab Qai Qf8 Qac4 QJ QaV Qac QcTv QcTx Qaa QN QG QBJ Qaz QavD Qct Qtc QcTy QcU2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

 
Theorem YiQT input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yah base key stop in
YsS bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->Yaw warmed ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\
evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YsS bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\
Yaw post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)
as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrN key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YD1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(YiQS input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done&_).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry)))as Hit.
destruct(YEf input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(YiQN ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YiQJ input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yce warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YiQL input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yce warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
Clear(YdZ sys warmed ex bs tx eq_refl Seed)
(proj1(Yce warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(YdZ warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl
(Yci warmed ex ef bs tx
(YdZ warmed warmed ex bs tx eq_refl(Yjj warmed bs tx))Snap)). }
2:{ exact(Yce ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YD1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QcU3.

Module QcU4.
Import Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QaA Qgd QbV Qar QY QT QbZ Qks QU QZX Qau QbG Qan Qap Qaj QaH QQ Qa8 Qab Qai Qbn Qjs Qf8 Q5q QJ QaV Qac QcTj QcTy QcU0 QcW Qaa QN QG Qaz QavE Qct Qtc QcU1 QcU3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem YiQU input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
reached body sys YaI dispatch ->reached YaI dispatch Ywi post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock ended ->
YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Ya post(strlit "msg")msg ->Ydc post child msg ->
YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yf7 post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yan post msg 152 first ->YaU post bs tx msg fence first base ->Yaw post ->
evaluate(Ywi,post)=(Ydt false rv,resumed) ->
Yaw ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YiPk post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate&last&Gate&Exit&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaI dispatch Yfz s ->
YaU s bs tx msg fence first base ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfz,s)=(Some(panSem.Return rv),last) ->
Yaw s ->target_step sys post s bs tx arr ->Yaw ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(YiQR dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Yce last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)|
(end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(Yn _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YiQT input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)
as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YiQQ dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Yce tail end_arm Frame Held)|exact EndSnap].
+change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAL tail bs tx msg fence first owns base Cover AfterTables).
+exact(Yz5 tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QcU4.

Module QxV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U.

Open Scope N_scope.

Import QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv.

Import QkT Qj3 QoB Qj4 Qda Q2z.
 
Definition Yiu {F}(start:state 64 F)(cut:N):=
forall x en r fin ev rec msg,
cut<=clock x ->reached QG.entry_call start Ycg x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypx x ev rec ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb68 r ->cut<=clock fin ->
Yj en ev 112=Word msg ->~Yiw en msg ->
Yfvq en.

Lemma Y4f {F}(start:state 64 F)low high:low<=high ->Yiu start low ->Yiu start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End QxV.

Module QcU5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPh Qe3 Qdk QaM QaF Qce Qqv QbPj QA4 QbPk QbPl Qaa QbPm Qer QcC9 QbI6 QbLT Q6a QbZ Qbn QPK Qbi Qbh QnK QeH QfH QMo Q9x Qtm Qa2 Qao QbNq.

Theorem YiQV input ctxt s0 k prep depth entry lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yg5I start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep YaY depth ->Yy depth=Yy prep ->reached YaY depth Ycs entry ->
YfjY entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(Yg5J start prep(proj1 M)At)as(o&ls&rt&ev&t&arg&Ro&Enter&Run&Eq&_).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(Y1p input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_&Fr&Ev&_).
assert(Active:YF prep ev)by(rewrite Eq;exact Ev).
destruct(Yd9C input ctxt s0 k prep ev lower D U P At Time Active)as(msg&Message&_).
assert(ActiveDepth:YF depth ev)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:Yj depth ev 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(YfBp depth entry ev msg Md ActiveDepth Cells Link Visit)as(te&cnt&Env&Count&Pos).
pose proof(Yg5K input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(Yg1O depth entry ev msg Md ActiveDepth(Ycf depth ev 112 Md Fr ltac:(lia)eq_refl)Link Visit Words)as Seed.
exact(Yfu9 input ctxt s0 k entry D(Yn _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End QcU5.

Module QcU6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbKd QbLR QbLO QbKb QMo QbM7 QbM5 Q9x Qtm QbKc QbKZ QbLQ QaA QgG Qar QaR QG Qaf QJ Qa2 Qci QT QN QU QdZ Qaz Qao.
Open Scope N_scope.

 
Definition YiQW {F}(en:state 64 F):=forall gate g u,
lreach Ycs en Yjq gate ->reached Yjq gate(bodyof g)u ->
(In g YfrW \/g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\
YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).

Lemma YiQX {F}(en:state 64 F):
code en=Yi ->YiQW en ->YftY en/\Yfvz en/\Yfvv en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&_).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YfrU;exact Layout.
+intros u hp a b At Ptr Pair.
rewrite<-YfrF in At.
destruct(Cats gate(strlit "get_code")u Pre At(or_intror eq_refl))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&Regions).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YftP;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+intros g u I At.
destruct(Yfrd en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate&Pre&Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&_).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+intros u At;destruct(Yfrd en u _ C At(or_intror eq_refl))as(gate&Pre&Sub).
rewrite<-YfrF in Sub.
destruct(Cats gate(strlit "get_code")u Pre Sub(or_intror eq_refl))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&Regions).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.

Import QbM6 QbM2 QbM1 QbJ3 QbI8 QaC QeH QbIL QbIN QbIX Qaj QQ Qaa.
Import finite_map.
End QcU6.

Module QcU7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.

Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbJ0 QbIX QbJ1 QHu Qcp QQm QY Qdc QbJ2 QacO QbE Qck QaT QbX Qgj Qak QlS Qfi QbHz Qmy Qm6 Qc6 QaI QcR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPh Qe3 Qdk QaM QaF Qce Qqv.

Import QbPk QbPm QcC9 QbI6 QbLT Q6a QbZ Qbn QPK Qbi Qbh QnK QfH Qtm Qa2 Qao QbNq.

Import Qau Qud Qdn QcC7 QuT QbPl QwM QbPj Qdi Qfk Qa7 QaY QA4 QcU5 QbLO QbKb QbKc QbKZ QbI8 QaC QeH QbKd Qaa Qci QHa QaA Qar.

Import QVj QcU6 Qer QbLN QbLP QbLR QbM1 QbJ3 QMo Q9x.
Local Opaque evaluate Yi guestAst.
 
Definition YiQY {F}(lower:N):YftF F:=
fun s written claim=>lower<=clock s ->YftS s written ->claim.


 
 
Definition YiQZ {F}(lower:N)(en:state 64 F):=forall gate g u,
lreach Ycs en Yjq gate ->reached Yjq gate(bodyof g)u ->lower<=clock u ->
(In g YfrW \/g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\
YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition YiQa {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,
reached Ycs en site u ->YN site(strlit "warm_address")xs ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in lower<=clock e ->
exists hp child warm,Yo e hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yx warm) /\
Ybe e hp warm/\
(forall gate written second a d,lreach Ycs en Yjq gate ->lreach Yjq gate site u ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
YdP u hp(YsH Ymd written)[auth_row written a;auth_row second d] ->
forall row,List.In row[auth_row written a;auth_row second d] ->Yav(YZ row)warm).






 
End QcU7.

Module QcU8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbI2 Q6c Qmy QdZ QG QbE7 Qel QC0 QDz Q1P Qau Qaj Qay QbI3 QbI5 QcH QbI6 QbIQ Qio QbIS QbIT QbIU Q8S QbIV QcD QgI QdP Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QbU Q0D QpP QbIX QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qkw Qo2 Qyq QbE9 QjD Qcb Qj2 Qql QjX Qaz Qcc Qcr QeQ Qan Qez Qb1 Qe9 Qh5 Qcj Qmt Qic Qbs Qem Qkp Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM QaO QbR Qje QdV Qbj Qdf Qbd QcF QmQ Qd7 QiC Qb2w Qb2y QCR QTd Qb3l QiI Qb3m QFr QEP QiX QsI QbKt Qb8O QBw QHu Qdc QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QQ QQm Qhw Qcp QbQ QaU QZz QT Qoh Qib Qly Qag Qm6 QN QlS Qaf Qb70 Qbt Qbb QaH QaQ QaW Qax6 Qnk QqE Qwe Qci Q1B QbN Qcv QiY QaM Qcs Qao Qft QfO Qdy Qax Qbl QfM QhT Qa2 Qab Qaa QJ QJ5 QcJ Qc6 QgO QaC Qar QZ QYg QaA QY Qbg QbG QdA QaR Qb8N Qbp QbKo QdC QbKs Q6z QbLC Q2g QaS Qqe QHJ QVL QZa Q1L QbKu QaI Qfi Qas Qb9 QbKv QbKr Q9x Qac QbKZ QbLD QbLE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation YrO:=(Yh guestFn_set_code).
Definition YiQb {F}(s:state 64 F)(dst:word 64):=
exists hp row,Yo s hp/\Yx row=dst/\YaB s hp row.
Lemma YiQc {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
Y7 s bs tx msg fence first owns ->Yo s h ->Yo t top ->
w2n h<=w2n top ->owns log YJ ->List.In spec tx_rows ->
Yj s tx(record_offset spec)=Word dst ->YiQb s dst ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t h log ->
Yeoe t spec dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field(h1&row&H1&Addr1&Rdy)Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as<-.
destruct(Ybl s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(q=row)by(apply(Ya7 s hp hp q row Rq(YaQ s hp row Rdy));congruence).
subst q.
assert(After:YaB t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(YcA _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YU in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(item=row)by(apply(Ya7 t top top item row Item(YaQ t top row After));congruence).
subst item;exact After.
Qed.
Theorem YiQd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbM bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
YiQb s dst ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->
evaluate(publish,s)=(Some(panSem.Return rv),t) ->
reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(YYa publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)
as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerN s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:Yeoe en spec dst).
{ exact(YiQc s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Yer4 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Yf9 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition YiQe {F}(en:state 64 F)written second tx dst key:=
forall hp a d,Yo en hp ->YdP en hp(YsH Ymd written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
YiQb en dst/\Yb5 32 owns key/\
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
Ybt en log/\YbM bs tx log bo arr floor/\w2n log+YJ<=w2n written/\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,
YZ row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.

Theorem YiQf {F}(en t:state 64 F)written second tx tab key val rv:
mapped en ->w2n written<=w2n second ->
Yig en written second ->YiQe en written second tx tab key ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->
Yj en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->Yig t written second.
Proof.
intros M Order(hp&a&d&H&A&Cap&Group)Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&log&buf&ws&dir&floor&msg&fence&first
&packet&stop&owns&R&Linked&Owned&Included&Names&Bounds&Before&Cover).
destruct(YiQd en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv
M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot
Linked Owned Tab Key Val R Run)as((Final&_) &Keep).
destruct publish_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaJ(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YU5 _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(Yw6 en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b&len&O&L&U).
apply(Keep b len cell O);destruct In as(Lo&Hi).
- unfold YB;lia.
- pose proof(proj1(Yda en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yx]in Low;lia.
Qed.
Theorem YiQg {F}(en t:state 64 F)written second tx ptr n hash rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Ya en(strlit "h")hash ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n ->
(forall x tab,reached YiD en publish x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->
YiQe x written second tx tab hash) ->
(forall x,reached YiD en(Yh guestFn_get_account)x ->
YfrC(Yh guestFn_get_account)x written second) ->
(forall x,reached YiD en(Yh guestFn_modify_state_commit)x ->YfsJ x written second) ->
Yig en written second ->evaluate(YiD,en)=(Some(panSem.Return rv),t) ->
Yig t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(Yfsm en(fun v=>Yig v written second)tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(Yig(Yl x)written second ->Yig(Yl y)written second);now rewrite E.
- intros x(h&a&d&H&A&Cap&_);eauto.
- intros x y h top _ Fr _ Live.
exact(YuD x y written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(YiQf x y written second tx tab hash desc v(path_mapped _ _ _ _ M Visit)Order Live
(Pub x tab Visit K Slot)Tab K V Slot Ev).
- intros b x y v[->| ->]Visit _ Live Ev.
+exact(YfsL x y written second v(path_mapped _ _ _ _ M Visit)
(eq_trans(YOE _ _ _ _ Visit)Base)Order Live(Get x Visit)Ev).
+exact(YfsK x y written second v(path_mapped _ _ _ _ M Visit)Order Live(Commit x Visit)Ev).
Qed.
Theorem YiQh {F}(start en t:state 64 F)written second tx ptr n r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YrO en ->
w2n YG<=w2n written ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n ->
(forall u x tab hash,reached YrO en YiD u ->Ya u(strlit "h")hash ->reached YiD u(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->
Yj x tx 48=Word tab ->YiQe x written second tx tab hash) ->
(forall x,reached YrO en(Yh guestFn_get_account)x ->YfrC(Yh guestFn_get_account)x written second) ->
(forall x,reached YrO en(Yh guestFn_modify_state_commit)x ->YfsJ x written second) ->
Yig en written second ->evaluate(YrO,en)=(r,t) ->Yaf r ->Yig t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp&a&d&H&A&Cap&G).
destruct(Yfsq en t hp n _ _ _ rv Me H Cap Len(Yfst start en M Base Visit)Run)
as(u&fin&At&Hash&Narg&Names&Ptr&Room&Keys&Dom&Byte&Mem&Rest&Back).
assert(Live:Yig u written second).
{ refine(YuD en u written second hp _ Pair H Ptr(Ylo _ _)ltac:(lia)Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(Yig(Yl t)written second);rewrite Back.
refine(YiQg u fin written second tx ptr n hp rv(path_mapped _ _ _ _ Me At)
(eq_trans(YOE _ _ _ _(Yn _ _ _ _ _ _ Visit At))Base)Order _ Hash _ Narg _ _ _ Live Rest).
+rewrite Keys;[exact Ts|cbn;tauto].
+unfold Ya;rewrite Names by discriminate;exact Code.
+intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+intros x V;exact(Get _(Yn _ _ _ _ _ _ At V)).
+intros x V;exact(Commit _(Yn _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCr(strlit "EvmErr")err(YrO,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaT _ _(proj1 code_avoids_evm)YrO en _ _(proj1 Me)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QcU8.

Module QcU9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import QbI0 QbHg QUE QbI1 QbHf QbQ QbI2 Q6c QF1 Qbg QdZ QbE7 Qel Qax Qbl QC0 QDz Q1P Qay QbI3 QbI5 QBw QcH QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qac Qbq QbJ Qbu QbIW Qrq QCk Qdz QbU Q0D QpP QbJ0 QbIX QbJ1 QHu Qcp QQm Qdc QbJ2 QacO Qck QaT QbX Qgj Qak QlS Qfi QbHz Qmy Qm6 Qc6 QaI QcR QbPg QZ QCW QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU QbPh Qe3 Qdk QaM QaF Qce Qqv QbPk QbPm QcC9 QbI6 QbLT Q6a QbZ Qbn QPK Qbi Qbh QnK QfH Qtm Qa2 Qao QbNq Qau Qud Qdn QcC7 QuT QbPl QwM QbPj Qdi Qfk Qa7 QaY QA4 QcU5 QbLO QbKb QbKc QbKZ QbI8 QaC QeH QbKd Qaa Qci QHa QaA Qar QVj QcU6 Qer QbM1 QbJ3 QMo Q9x QbLN QbLR QbLP QbKr QbLD QHJ QcU7 QcU8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Definition YiQi {F}(guard:YftF F)(query:YftA F)root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e YiD v ->Ya v(strlit "h")hash ->
reached YiD v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->
Yj x tx 48=Word tab ->guard x written(YiQe x written second tx tab hash)) /\
(forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\
(forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(YfsJ x written second)).

Definition YiQj {F}(guard:YftF F)(lookup:YftB F)(query:YftA F)(en:state 64 F):=forall gate written second,
lreach Ycs en Yjq gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
forall site f xs,Yfkz f=true ->YoY f=false ->YN site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Yjq gate site xs written second
else if bool_decide(f=strlit "htab_set")then True
else if bool_decide(f=strlit "recover_authority")then True
else if account_query f then YftC query Yjq gate site f xs written second
else if bool_decide(f=strlit "increment_nonce")then YftH guard query Yjq gate site xs written second
else YiQi guard query Yjq gate site xs written second.

Definition YiQk {F}:=YiQj(@YftT F)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiQl {F}(lower:N):=YiQj(@YiQY F lower)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiQm {F}(lower:N)(entry:state 64 F):=YiQZ lower entry/\YiQl lower entry/\
(forall u,reached Ycs entry(YKJ false)u ->lower<=clock u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached Ycs entry(Yh guestFn_destroy_storage)u ->lower<=clock u ->Y2N u) /\YiQa lower entry.
Definition YiQn {F}(start:state 64 F)lower:=forall prep depth entry,
reached QG.entry_call start preparation prep ->reached preparation prep YaY depth ->
Yy depth=Yy prep ->reached YaY depth Ycs entry ->YiQm lower entry.
Lemma YiQo {F}(g h:YftF F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->
YiQj g(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en ->YiQj h(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+intros x X;exact(Map x written _(C x X)).
Qed.
 
Theorem YiQp {F}(entry:state 64 F):YiQm 0 entry ->
YiQW entry/\YiQk entry/\
(forall u,reached Ycs entry(YKJ false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached Ycs entry(Yh guestFn_destroy_storage)u ->Y2N u) /\Yfmt entry.
Proof.
intros(R&G&J&Dt&Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(YiQo _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End QcU9.

Module QcUA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5.

Import QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbKZ.
Local Opaque arithmetic_reader arithmetic_read_only YeR bodyof Yi guestAst.

Import QZz QbLF QbIb QbLG QbLH.

Import QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav.

Import Q0L QOj QbLL.

Import QbLM QqE Qwe.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f&&YeR Ylh(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YiQq {F}(start parent gate x z:state 64 F)written second tab q f xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs parent ->
lreach Ycs parent Yjq gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->
(tab=written \/tab=second) ->List.In f prefix_accounts ->lreach Yjq gate q x ->YN q f xs ->
QJ.entry_call x f xs b ls rt ->Yig x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
(forall k,List.In k YzD ->YhL start k) ->
(forall v,reached Ycs parent YvO v ->Y8 v) ->Yft9 gate written second ->
Yig z written second/\Yw2 z tab=Yw2 x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q&Checked).
pose proof(Yac _ _ _ _ At)as P.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ ToX)Ent)as Id.
pose proof(YRp _ _ _ _ _ _ _ _ _ P Here Ent _ _(reached_root _ _))as V.
pose proof(YfsD start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite<-Id in Checked.
exact(Yft4 _(set_locals ls(dec_clock x))z written second tab 5 o(path_mapped _ _ _ _ M ToX)
(eq_trans(YOE _ _ _ _ ToX)Base)Order Which Checked Layout
(YXO x _ written second Order eq_refl eq_refl eq_refl Pair)E Good).
Qed.

Theorem YiQr {F}(gate x z:state 64 F)written second q xs b ls rt o:
mapped gate ->lreach Yjq gate q x ->w2n written<=w2n second ->
Yfmi Yjq gate q xs written second ->Yig x written second ->
QJ.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
Yig z written second/\Yw2 z second=Yw2 x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id;rewrite YfrF in Id;subst b.
set(call:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:YdP call hp(YsH Ymd written)[auth_row written a;auth_row second d]).
{ apply(Yw6 x call hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Yfmg call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)
as(top&Pt&Al&Size&New);split;[exists top,a,d;auto|].
exact(Yfsz x z hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs&_&L&_);rewrite(proj1 Mx)in L;exfalso.
exact(YhN(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L call z err(proj1 Mx)E).
Qed.
End QcUA.

Module QcUB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5.

Import QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbKZ.
Local Opaque arithmetic_reader arithmetic_read_only YeR bodyof Yi guestAst.

Import QZz QbLF QbIb QbLG QbLH.

Import QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav.

Import Q0L QOj QbLL.

Import QbLM QbIa Qm6 QbHz Qalc QmZ QbIT.

Import QcUA.
Example valid_insert_sites:allcalls(strlit "htab_set")Yiv=
[YflC(strlit "written");YflC(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.

Theorem YiQs {F}(start parent gate chosen x t:state 64 F)ev written second key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycs parent Yjq gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
lreach Yjq gate Yiv chosen ->w2n written+88<=w2n second ->
Yig chosen written second ->Yw2 chosen written<=w2n key ->Ya chosen(strlit "authority")key ->
lreach Yiv chosen q x ->Yfru(strlit "set_for")q=false ->YN q(strlit "htab_set")xs ->
QJ.entry_call x(strlit "htab_set")xs b ls rt ->Yig x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yaf o ->
(forall k,List.In k YzD ->YhL start k) ->
(forall v,reached Ycs parent YvO v ->Y8 v) ->Yft9 gate written second ->
Yig t written second/\Yw2 t second=Yw2 x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(YfB _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=YflC(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:Yfru(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(YpL _ _ _ _ _ _ Body Path)as Full.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Full)))as C.
destruct(Ydh x _ _ b ls rt _ _ _ 0%nat _ _ C Ent Yfj7 eq_refl eq_refl)as(tab&_&Read&Tab).
change(Ya x(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YiH _ _ _ _ _(proj1(proj2 pair_local_scope))Full),W in Read;injection Read as<-.
destruct selection_shapes as(_&_&_&_&_&_&_&Stable).
assert(Kx:Ya x(strlit "authority")key)by(unfold Ya;rewrite(YiH _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(Yft7 start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bound Path Mark Cs Arena(fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh
(YpL _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity)Call Enter)))as End.
destruct(Yfme start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)
as(New&Keep).
- intros dst k T K;unfold Ya in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as<-;injection K as<-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold Ya in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End QcUB.

Module QcUC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5.

Import QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbKZ.
Local Opaque arithmetic_reader arithmetic_read_only YeR bodyof Yi guestAst.

Import QZz QbLF QbIb QbLG QbLH.

Import QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav.
Example account_exists_end_quote:YeR Ylh(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.


Import QcUB QbLM QcUA.
Lemma YiQt f:Yfrw f=true ->YoY f=false ->arithmetic_reader 8 f=false ->
List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold Yfrw in Write;apply orb_true_iff in Write as[Left|Right].
- unfold Yfrv in Left;apply existsb_exists in Left as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem YiQu {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycs parent Yjq gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
lreach Yjq gate Yiv chosen ->w2n written+88<=w2n second ->
Yig chosen written second ->Yw2 chosen written<=w2n key ->
Yw2 chosen second<=w2n key ->Ya chosen(strlit "authority")key ->
lreach Yiv chosen site u ->Yfru(strlit "set_for")site=true ->
(forall k,List.In k YzD ->YhL start k) ->
(forall v,reached Ycs parent YvO v ->Y8 v) ->Yft9 gate written second ->
(forall q xs,YN q(strlit "get_code")xs ->Yfmi Yjq gate q xs written second) ->
Yig u written second/\Yw2 u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yig x written second/\Yw2 x second<=w2n key).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(YXO x y written second ltac:(lia)Data Dom Byte Rows)|].
assert(Keep:Yw2 y second=Yw2 x second).
{ apply YflF;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(Yft2 Yiv chosen P(Yfru(strlit "set_for"))Ylh Yfrw
Mc(fun x y _=>Same x y)_ _(proj2 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(Ydk no_reads Yg5 q Leaf x z o(Yc2 _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(YpL _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:Yig z written second/\Yw2 z second=Yw2 x second).
{ destruct(YoY f)eqn:Fee.
- exact(Yft6 parent gate ev written second second q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+destruct Ent as(vs&_&Look&_);pose proof(Yc2 _ _ _ _(proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
pose proof(YbQ 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)as Data.
split;[exact(YXO x z written second ltac:(lia)Data D B Rows)|].
apply YflF;unfold Yj;now rewrite(f_equal fst Data:memory z=memory x).
+destruct(YiQt f Ok Fee Read)as[Account|[->| ->]].
*exact(YiQq start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia)
(or_intror eq_refl)Account Full Here Ent Rows E Good Cs Arena Inputs).
*exact(YiQr gate x z written second q xs b ls rt o(path_mapped _ _ _ _ M Gate)Full ltac:(lia)
(Codes q xs Here)Rows Ent E Good).
*exact(YiQs start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi
Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End QcUC.

Module QcUD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5.

Import QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbKZ.
Local Opaque arithmetic_reader arithmetic_read_only YeR bodyof Yi guestAst.

Import QZz QbLF QbIb QbLG QbLH.

Import QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav.

Import QOj Qalc.
Definition Y6B:=match Ygg with While _ body=>body|_=>Skip end.
Example before_selection_quote:
before_setter YfmM Ylh(arithmetic_reader 8)Y6B=true/\
YfmM YZ4=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YiQv {F}(en before:state 64 F)written second:
mapped en ->w2n written<=w2n second ->Yig en written second ->
lreach Y6B en YZ4 before ->Yig before written second.
Proof.
intros M Order Init Path.
refine(Yft2 Y6B en(fun v=>Yig v written second)
YfmM Ylh(arithmetic_reader 8)M(fun x y _=>YXO x y written second Order)
_ _(proj1 before_selection_quote)YZ4 before Init Path(proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YXO x z written second Order(Ydk no_reads Yg5 q Leaf x z o
(Yc2 _ _ _ _(proj1 M)P)E)D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair(vs&Args&Look&Tick)E Flow.
pose proof(Yc2 _ _ _ _(proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YXO x z written second Order(YbQ 8 f Read _ _ _ _ Look
(set_locals ls(dec_clock x))z o C E)D B Pair).
Qed.

Example iteration_setter_scope:
inside_mark YfmK YfmL Y6B=true/\
List.filter YfmK(subs Y6B)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfmN].
Proof. vm_compute;split;reflexivity. Qed.

Theorem YiQw {F}(en u:state 64 F)q args key written second:
mapped en ->w2n written<=w2n second ->Yig en written second ->
lreach Y6B en q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->
exists before chosen,lreach Y6B en YZ4 before/\Yig before written second/\
Ya before(strlit "authority")(n2w 0) /\evaluate(YCQ,before)=(None,chosen) /\
Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yiv chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(YfmQ Y6B en u q args key(proj1 iteration_setter_scope)(proj2 iteration_setter_scope)
Path Here K)as(before&chosen&Visit&Rest).
exists before,chosen;exact(conj Visit(conj(YiQv en before written second M Order Init Visit)Rest)).
Qed.
End QcUD.

Module QcUE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5.

Import QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbKZ.
Local Opaque arithmetic_reader arithmetic_read_only YeR bodyof Yi guestAst.

Import QZz QbLF QbIb QbLG QbLH.

Import QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav.

Import Q0L QOj QbLL.

Import QbLM QbIa Qm6 QbHz Qalc QmZ QbIT.

Import QcUC QcUD QcUB.
Theorem YiQx {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycs parent Yjq gate ->Yfmt parent ->Ya gate(strlit "written")written ->
Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yhq=Some(ValWord(n2w 0)) ->
w2n written+88<=w2n second ->YN site(strlit "htab_set")xs ->
lreach Yjq gate Y6B iter ->Yig iter written second ->
lreach Y6B iter site u ->(forall k,List.In k YzD ->YhL start k) ->
(forall v,reached Ycs parent YvO v ->Y8 v) ->Yft9 gate written second ->
(forall q args,YN q(strlit "get_code")args ->Yfmi Yjq gate q args written second) ->
QJ.entry_call u(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "t")tab ->
Ya u(strlit "authority")key ->Yw2 u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(YpL _ _ _ _ _ _ Iter Visit)as Path.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Iter)))as Mi.
destruct(YiQw iter u site xs key written second Mi ltac:(lia)Init Visit Here K)
as(before&chosen&P&Seed&K0&Test&Kc&NZ&Suffix).
destruct(Yft8 _ gate before chosen key(YpL _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond&Body).
assert(Bounds:forall local,local=written \/local=second ->
Yig chosen written second/\Yw2 chosen local<=w2n key).
{ intros local Which;exact(Yft5 start parent gate before chosen written second local key M Base Root Pre Warm W S Zero
Cond ltac:(lia)Which Seed K0 Test Kc NZ Cs Arena
(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh
(YpL _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity)Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair&Bw).
pose proof(YfB _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:Yfru(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)(Yac _ _ _ _ Path)))as From.
destruct(Ydh u _ _ b ls rt _ _ _ 0%nat _ _(YP _ _(proj1 M)_ _ From)Ent Yfj7 eq_refl eq_refl)
as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YiH _ _ _ _ _(proj1(proj2 pair_local_scope))Path),W in Read;injection Read as<-.
exact(proj2(Yft7 start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bw Suffix Dest Cs Arena(fun q args x b ls rt Path Call Ent=>Queries q(strlit "account_exists")args x b ls rt
(YpL _ _ _ _ _ _ Body Path)ltac:(vm_compute;reflexivity)Call Ent))).
- assert(Dest:Yfru(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)(Yac _ _ _ _ Path)))as From.
destruct(Ydh u _ _ b ls rt _ _ _ 0%nat _ _(YP _ _(proj1 M)_ _ From)Ent Yfj7 eq_refl eq_refl)
as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "set_for")tab)in Read.
unfold Ya in Read;rewrite(YiH _ _ _ _ _(proj2(proj2 pair_local_scope))Path),S in Read;injection Read as<-.
exact(proj2(YiQu start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair
Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End QcUE.

Module QcUF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5.

Import QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbKZ.
Local Opaque arithmetic_reader arithmetic_read_only YeR bodyof Yi guestAst.

Import QZz QbLF QbIb QbLG QbLH.

Import QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav.

Import QOj Qalc Qck QcUD.
Definition YiQy(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition YiQz(p:prog 64):=YiQy p||Ylh p.
Example iteration_traversal_checks:
YeR YiQz(fun _=>false)Yjq=true/\
forallb(fun p=>negb(YiQz p) ||forallb(fun q=>negb(Yfmd q))(subs p))(subs Yjq)=true/\
List.filter YiQy(subs Yjq)=[Y6B] /\
List.filter(YiZ YiQy)(subs Yjq)=[Ygg] /\
inside_mark YiQy Yfkm Yjq=true/\
YeR Yfl2 Yfl3 Y6B=true/\
forallb(fun p=>negb(Yfl2 p) ||forallb(fun q=>negb(Yfkm q))(subs p))(subs Y6B)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiR0 {F} mark p(s:state 64 F)q u:
lchild p s q u ->mark q=true ->YiZ mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[YiZ];try exact M;
try(apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.

Lemma YiR1 {F} root(start t:state 64 F)q mark parent:
mark root=false ->List.filter(YiZ mark)(subs root)=[parent] ->
lreach root start q t ->mark q=true ->exists s,lreach root start parent s/\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(YiZ mark)(subs root)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(YiR0 _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.

Theorem YiR2 {F}(gate iter:state 64 F)written second:
mapped gate ->w2n written<=w2n second ->Yig gate written second ->
(forall x,lreach Yjq gate Y6B x ->
forall r t,Yig x written second ->evaluate(Y6B,x)=(r,t) ->
YaW r ->Yig t written second) ->
lreach Yjq gate Y6B iter ->Yig iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check&Scope&Only&Parent&_).
assert(On:YiQy Y6B=true)by(vm_compute;reflexivity).
destruct(YiR1 Yjq gate iter _ YiQy _ ltac:(vm_compute;reflexivity)Parent Path On)as(h&Visit&Edge).
pose(P:=fun x:state 64 F=>Yig x written second).
assert(Head:P h).
{ refine(Yfkl Yjq gate P(fun x y=>YXO x y written second Order)
YiQz Yfmd(fun _=>false)Ygg h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+assert(In:List.In p(List.filter YiQy(subs Yjq)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YXO x t written second Order(Ydk no_reads Yg5 p Pure x t r
(Yc2 _ _ _ _(proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->Yfmd p=true ->Yfmd q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[Yfmd];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(YXO h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End QcUF.

Module QcUG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import QbJc QbKo QbJe QbJd QcY Qdx QbKs QbKr QbLE QbLD QHJ QbE8 Qih QdC QaC QaN QtS Qbf Q0d Qoo QMt QdI Qam Qeb Qsk Qbc QaD Qaw QbKe QoK Q5k QaR QlS QaW Qbt QzI QbV Qoh Qak QaH QaQ Qb1 Qbp Qbb QVL QbG QgZ QRc Qd5 QbKA QbKh QbKi Qa9 Qbk Qaz Qby QbKm QbKn QbKc Qu1 QbLQ QbLO QeH Qar QaA QaI QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc QdJ Qjp Q88 QbIv QbIw QbIx QbJ3 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QZz QbLF QbIb QbLG QbLH QbLI QbLJ QbIu QbKl QbLK QbKp Qva QbI QxK Qav Q0L QOj QbLL QbLM QbIa Qm6 QbHz Qalc QmZ QbIT QcUC QcUD QcUB QcUE QcUF QbKa QbKZ QbLN QbLP QbLR QcU7 QcU8 QcU9 QaV Qa2 QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Opaque arithmetic_reader arithmetic_read_only YeR.
Definition YiR3 {F}:=YiQj(@YftG F)(@Yfmi F)(@YfsC F).
Definition YiR4 {F}:=YiQj(@YftT F) (@YftQ F)(@YftR F).
Lemma YiR5 {F}(en gate:state 64 F)written second:
YiR3 en ->lreach Ycs en Yjq gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yft9 gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(YfB _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with YN _ ?f _=>
pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)Here ltac:(discriminate))as Source;
change(YftD Yjq gate site f xs written second)in Source;
exact(Source u b ls rt Path Ent)end.
Qed.
Theorem YiR6 {F}(start en:state 64 F)ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs en ->FLOOKUP(globals start)Yhq=Some(ValWord(n2w 0)) ->(forall key,List.In key YzD ->YhL start key) ->(forall v,reached Ycs en YvO v ->Y8 v) ->Yfmt en ->YiR3 en ->
forall gate written second,lreach Ycs en Yjq gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
forall site f xs,Yfkz f=true ->YoY f=false ->YN site f xs ->
f<>strlit "htab_set" ->Yhx Yjq gate(fun t=>Yig t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(YftJ f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(YRp _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Prefix)ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx&Ts&Pub&Get&Commit).
destruct(YfWz en u site xs b ls rt(YP _ _(proj1 Ms)_ _ Root)
(Yn _ _ _ _ _ _(Yac _ _ _ _ Prefix)(Yac _ _ _ _ Path))Here Ent)
as(-> &ptr&n&Ptr&Len&_).
refine(YiQh start _ t written second tx ptr n r Ms Base Full
(Yfoa start en gate written Ms Base Root Prefix W)ltac:(lia)Ts Ptr Len Pub _ Commit
(YXO u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)Run Good).
intros x V;exact(YfsD start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W
(Yn _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
pose proof(YRp _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(Yn _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get&Commit).
pose proof(entry_body _ _ _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 Ms)_ _ At)Path)Ent)as Id.
change(b=Yh guestFn_increment_nonce)in Id;subst b.
refine(YfsO _ t written second r(path_mapped _ _ _ _ Ms Full)(eq_trans(YOE _ _ _ _ Full)Base)
ltac:(lia) (YXO u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)_ Commit Run Good).
intros x V;exact(YfsD start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W
(Yn _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(YfsB _ gate written second 5(path_mapped _ _ _ _ Ms At)
(eq_trans(YOE _ _ _ _ At)Base)ltac:(lia)
f site xs u b ls rt r t(YftE f Q)(Yac _ _ _ _ Path)
Here Ent _ Pair Run Good).
pose proof(YRp _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
exact(YfsD start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q
(entry_body _ _ _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 Ms)_ _ At)Path)Ent)
(Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
exact(Yfl7 _ gate site xs written second(path_mapped _ _ _ _ Ms At)
(eq_trans(YOE _ _ _ _ At)Base)ltac:(lia) (Yfob start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(Yfmj Yjq gate site xs written second
(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix)))ltac:(lia)Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _(YpL _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Rows site u xs _ ls rt(Yac _ _ _ _(YpL _ _ _ _ _ _ Prefix Path))Here Enter)
as(h&child&warm&Heap&Limit&Ev&Slot&Ready&AwayRows).
assert(Eq:h=hp)by(change(Yo u h)in Heap;unfold Yo in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:YdP e hp(YsH Ymd written)[auth_row written a;auth_row second d]).
{ apply(Yw6 u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YiR7 input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->YiR4 en ->YiR3 en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached Yjq gate b e ->YftR b e written second ->YfsC b e written second).
{ intros b e Visit(Setters&Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(Yfrk input ctxt s0 k en gate written second _ v a d D Root Prefix W
(Yn _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach Yjq gate site u ->QJ.entry_call u f xs b ls rt ->
reached Yjq gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YRp _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Journal:forall p x,reached Yjq gate p x ->YftS x written).
{ intros p x At log J;exact(YftL start en gate x written p log
(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D))
(Qau.Yae _ _ _ D)Root Prefix W At J). }
cbv beta iota zeta delta[YiR4 YiR3 YiQj]in Raw|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(Yfrk input ctxt s0 k en gate written second _ _ a d D Root Prefix W(Into _ _ _ _ Path Ent)
(Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;exact(Query _ _(Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get&Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
*pose proof(YftJ f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx&Ts&Pub&Get&Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)(Yn _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem YiR8 input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->YftY en ->YiQk en ->YiR4 en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts&Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach Yjq gate site u ->QJ.entry_call u f xs b ls rt ->
reached Yjq gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YRp _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached Yjq gate(bodyof name)e ->
YftR(bodyof name)e written second).
{ intros name e Ok At;apply(YftX input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia)At Ok);split.
- intros g u I Path;exact(Accounts g u I(Yn _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d(Yn _ _ _ _ _ _ At Path)). }
assert(C:code gate=Yi)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))).
cbv beta iota zeta delta[YiQk YiR4 YiQj]in Mut|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _(Yc2 _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d(Into _ _ _ _ Path Ent)H).
apply(Yw6 u _ hp hp _ _ Pair(N.le_refl _)eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _(Yc2 _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account(Into _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_&Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
*pose proof(YftJ f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx&Ts&Pub&_&Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
Qed.
Theorem YiR9 {F}(start en:state 64 F)ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs en ->
FLOOKUP(globals start)Yhq=Some(ValWord(n2w 0)) ->
(forall k,List.In k YzD ->YhL start k) ->
(forall v,reached Ycs en YvO v ->Y8 v) ->
Yfmt en ->YiR3 en ->
forall gate written second site s xs,
lreach Ycs en Yjq gate ->lreach Yjq gate site s ->
Yfkm site=true ->YN site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
Yig gate written second ->Yig s written second/\
forall b ls rt tab key,QJ.entry_call s(strlit "htab_set")xs b ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "t")tab ->Ya s(strlit "authority")key ->
Yw2 s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>Yig x written second).
assert(Codes:forall q args,YN q(strlit "get_code")args ->Yfmi Yjq gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q(strlit "get_code")args
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call ltac:(discriminate)). }
pose proof(YiR5 en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach Yjq gate Y6B iter ->P iter ->
(forall p,Yfl2 p=true ->ProofBatch0063.QhT.Ywu Y6B iter P p) /\
(forall p f args,Yfl3 f=true ->YN p f args ->Yhx Y6B iter P p f args)).
{ intros iter Iter Initial.
refine(Yfl4 start iter Y6B written second M
(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Iter))ltac:(lia)_).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(YpL _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(Yfme start gate q args written second M Base Gate Order W S Call
u b ls rt r t Full Pair Ent Run Good(fun tab key=>YiQx start en gate iter u ev written second q args b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(YoY f)eqn:Fee.
+exact(proj1(Yft6 en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix
ltac:(lia)(or_introl eq_refl)Fee u b ls rt r t Full Pair Ent Run)).
+exact(YiR6 start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S
q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_&_&Only&_&Inside&Check&Scope).
assert(Each:forall iter,lreach Yjq gate Y6B iter ->P iter).
{ intros iter Visit;apply(YiR2 gate iter written second Mg ltac:(lia)Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves&Calls).
exact(YEc Y6B x P Yfl2 Yfl3
(path_mapped _ _ _ _ Mg(Yac _ _ _ _ At))
(fun x y _=>YXO x y written second ltac:(lia))Leaves Calls Check r t Initial Run Flow). }
destruct(Y1f YiQy Yfkm Yjq gate s site Inside Path Mark)
as(body&iter&Bind&Visit&LocalPath).
assert(In:List.In body(List.filter YiQy(subs Yjq)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves&Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(YiQx start en gate iter s ev written second site xs b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(Yfkl Y6B iter P(fun x y=>YXO x y written second ltac:(lia))
Yfl2 Yfkm Yfl3 site s(path_mapped _ _ _ _ Mg(Yac _ _ _ _ Visit))
Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem YiRA {F}(start en:state 64 F)ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs en ->
FLOOKUP(globals start)Yhq=Some(ValWord(n2w 0)) ->
(forall k,List.In k YzD ->YhL start k) ->
(forall v,reached Ycs en YvO v ->Y8 v) ->
Yfmt en ->YiR3 en ->Yfko en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(YiR9 start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs
gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma YiRB {F} root(start:state 64 F)lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaO _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma YiRC {F}(en:state 64 F)lower:
lower<=clock(snd(evaluate(Ycs,en))) ->
YiQm lower en ->YiQm 0 en.
Proof.
intros End(R&Old&J0&Dt&Wm).
pose proof(YiRB _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B(Time _ _(Yn _ _ _ _ _ _(Yac _ _ _ _ A)B))C).
- unfold YiQl in*.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(Yac _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
pose proof(Yn _ _ _ _ _ _ G(Yac _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by(apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(YbK _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _(Yn _ _ _ _ _ _ Run X))).
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
pose proof(Yn _ _ _ _ _ _ G(Yac _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by(eapply YftJ;eassumption).
rewrite Fun in Here.
pose proof(YbK _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
*intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T
(Time _ _(Yn _ _ _ _ _ _ Run(Yn _ _ _ _ _ _ V X)))).
*intros x X _;exact(C x X(Time _ _(Yn _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _(YbK _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End QcUG.

Module QLy.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdP Qbw Qds Qip QJ Qaf Qao Qbq Qag QN Qa2 QfU QaU QDT.


Open Scope N_scope.
Import QhT QQ Qab Qaa Qbh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.

Import QpP Q8Q Qa2 QdP Qac Qag.
Local Opaque evaluate Yi guestAst.
 
Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaW o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YN a f xs ->QJ.entry_call u f xs b ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yaf o ->cut<=clock t ->P call ->P t.

Lemma lexical_done p s o t:YeR phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaW o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ms.
refine(YEc p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaO _ _ _ _(Yac _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(YpL _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(YpL _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia)
(Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Yac _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;
repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition YiRD q u:=exists a v,phrase a=true/\lreach root en a v/\cut<=clock v/\P v/\reached a v q u.
Definition YiRE q u:=exists a v f xs b ls rt,callee f=true/\lreach root en a v/\YN a f xs/\
QJ.entry_call v f xs b ls rt/\let call:=set_locals ls(dec_clock v)in cut<=clock call/\P call/\reached b call q u.
Theorem YiRF q u:YeR phrase callee root=true ->P en ->reached root en q u ->cut<=clock u ->
(lreach root en q u/\YeR phrase callee q=true/\P u) \/YiRD q u \/YiRE q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex&Ok&Ps)|[(a&v&Hit&Lex&Cv&Pv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Pv&In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(YdOJ _ _ _ _ Edge)as[Step|(f&xs&ls&rt&Here&Enter& ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YeR]in Ok;rewrite Hit in Ok.
+lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[YeR]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[YeR];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(YbK _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YQ _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End QLy.

Module QcUH.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdP Qbw Qds Qip QJ Qaf Qao Qbq Qag QN Qa2 QfU QaU QDT.


Open Scope N_scope.
Import QhT QQ Qab Qaa Qbh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.

Import QpP Q8Q Qa2 QdP Qac Qag.
Local Opaque evaluate Yi guestAst.
Import QLy.
Local Opaque evaluate Yi guestAst.
Import Q8R.
Local Opaque evaluate Yi guestAst.
 
Lemma YiRG {F} p q(s:state 64 F)r u:reached(Seq p q)s r u ->
r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma YiRH {F} g p q(s:state 64 F)r u:reached(If g p q)s r u ->
r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0/\reached p s r u) \/(w=n2w 0/\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma YiRI {F} x sh e p(s:state 64 F)r u:reached(Dec x sh e p)s r u ->
r=Dec x sh e p \/exists val,eval s e=Some val/\sh=shape_of val/\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma YiRJ {F} key sh f args tail(s:state 64 F)r u:reached(DecCall key sh f args tail)s r u ->
r=DecCall key sh f args tail \/exists b ls rt,QJ.entry_call s f args b ls rt/\
(reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\shape_of val=rt/\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma YiRK {F} dst f args(s:state 64 F)r u:reached(Call(Some(dst,None))f args)s r u ->
r=Call(Some(dst,None))f args \/exists b ls rt,QJ.entry_call s f args b ls rt/\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma YiRL {F} k x e(s:state 64 F)r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiRM {F} (s:state 64 F)r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiRN {F} e(s:state 64 F)r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
End QcUH.

Module QcUI.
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
Import SourceSemantics Parameters.
Import Qak QaH QcN QXl QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY QbIK QbIJ QbI9 QbI2 QbI3 Qtm QmZ SiteEm Qa2 Qci QJ Qao Qaf QG QQ QT QN Qab Qmy QdZ QcUH QVj QbM2 Qm6 QcR Qax QbI8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition YiRO(q:prog 64):bool:=Yfvs q||
(bool_decide(List.length(ep_subs q)=List.length(ep_subs(YKJ true))) &&bool_decide(ep_callees q=ep_callees(YKJ true))).
Definition YiRP:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YiRQ:=match YiRP with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match YiRQ with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match YiRQ with Seq _ p=>p|_=>panLang.Skip end.
Definition YiRR:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(Ynw f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YiRR.
Lemma YiRS:forallb(YaG YiRO in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))YiRP.
Proof. reflexivity. Qed.
Example lookup_shape:YiRP=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]YiRQ.
Proof. reflexivity. Qed.
Example YiRT:YiRQ=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(YiRO q))[destroy;YiRP;YiRQ;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.

change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem YiRU {F}(s:state 64 F)q u:mapped s ->Y2N s ->reached destroy s q u ->YiRO q=true ->False.
Proof.
intros M(ts&tab&Ts& (Dom&Stored) &Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1&P2&P3&P4&P5&P6&_).
rewrite destroy_shape in At;destruct(YiRI _ _ _ _ _ _ _ At)as[Eq|(v&LoadedValue&_&In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yj in Stored;rewrite Stored in LoadedValue;injection LoadedValue as<-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in*.
rewrite lookup_shape in In;destruct(YiRJ _ _ _ _ _ _ _ _ In)as[Eq|(pc&ls&rt&Enter&In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=Yi)by exact(proj1 M).
destruct In1 as[In1|(old&z&Get&_&_&In1)].
{ pose proof(YaT YiRO in_lookup YiRS pc(set_locals ls(dec_clock entry))q u C
(Yeq YiRO in_lookup YiRS entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(Ydh entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0& -> &V0&K0).
destruct(Ydh entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1&_&_&K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaS).
rewrite T in V0;injection V0 as<-.
pose proof(Yczd(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in*.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite YiRT in In1;destruct(YiRG _ _ _ _ _ In1)as[Eq|[In2|(m&Run&_)]].
- rewrite<-YiRT in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(YiRH _ _ _ _ _ _ In2)as[Eq|(w&_& [(_&In3)|(_&In3)])].
+rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+rewrite(YiRN _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+rewrite(YiRM _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:YiRO(YKJ true)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YiRV {F}(s u:state 64 F):mapped s ->Y2N s ->reached destroy s(YKJ true)u ->False.
Proof. intros M E At;exact(YiRU s _ u M E At delete_is_a_write). Qed.
Theorem YiRW {F}(s u:state 64 F)site:mapped s ->Y2N s ->reached destroy s site u ->Yfvs site=true ->False.
Proof. intros M E At K;refine(YiRU s site u M E At _);unfold YiRO;rewrite K;reflexivity. Qed.
End QcUI.

Module QcUJ.
Import QcU9 QcUG QVj QcUI.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLP QbJ3 QbLN QbIX QbIW QbLT QbIT QbI6 QbM2 Qak QbM1 QbLU QEh QbIM QbIQ QbIP QbIL QbI2 QbI3 Qtm QbI8 QJ Qao Qaf QG QaR QaC QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbM5 QbM6.
Definition YiRX {F}(en:state 64 F):=
(forall u,reached Ycs en(YKJ false)u ->
exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached Ycs en(Yh guestFn_destroy_storage)writer ->Y2N writer) /\
Yfmt en/\YiR4 en/\
(Yfvx en(fun _=>True) \/
Yfvv en/\Yfvx en(fun x=>x<>Yba(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qjp Qau Qaj Qva QxK Qav.
Theorem YiRY input ctxt s0 k en ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
(forall v,reached Ycs en YvO v ->Y8 v) ->Yfu7 en ->YiRX en ->YfkS en.
Proof.
intros D start Root Active Low Room Arena Seed(Journal&Destroy&Warm&Nonfee&Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(Yfu9 input ctxt s0 k en D Root Seed)as Keys.
pose proof(YiRA start en ev Active Low Room M(Yae _ _ _ D)Root
(YGx _ _ D)(Qva.YZg _ _ _ _ D)Arena Warm(YiR7 input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+destruct(YfuC en u(proj1 Me)At)as(writer&Prior&Path).
exfalso;exact(YiRV writer u(path_mapped _ _ _ _ Me Prior)(Destroy writer Prior)Path).
+destruct(Journal u At)as(bs&tx&msg&fence&first&owns&log&Rows&Own&G).
exact(Yfkg en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[Yba(strlit "ev")168;k;v]))as[(k1&v& ->)|Cold].
{ exact(Yfmv start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[Yba(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key&value& ->);destruct Insert as[Legacy|(Rows&_)].
- apply(Yfkj en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+discriminate.
+discriminate.
+exact Logic.I.
- exact(Yfvw input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(Yfkj en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic(x=Yba(strlit "ts")24))as[->|Other].
+assert(Mark:Yfvs site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(YfuA Yfvs en s site(proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me)Visit Mark)as(w&Hit&Path).
exfalso;exact(YiRW w s site(path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (Qa2.Yac _ _ _ _ Path)Mark).
+destruct(Yfkm site)eqn:Pair.
2:{ assert(ColdRow:x<>Yba(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_&Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(Yfkq site x key value H Pair)as LocalArg.
destruct LocalArg as(name& -> &N);exact(Yfkp input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.

Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLP QbJ3 QbLN QbIX QbIW QbLT QbIT QbI6 QbM2 Qak QbM1 QbLU QEh QbIM QbIQ QbIP QbIL QbI2 QbI3 Qtm QbI8 QJ Qaf QG QaR QaC QQ QT QN Qaa Qab QbM5 QbKc QbM6 QbIN Qu1 Qad Qao Qa2 Qci Qm6 QdZ QbM7.
Theorem YiRZ {F}(en:state 64 F):
code en=Yi ->
(forall u,reached Ycs en(YKJ false)u ->
exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached Ycs en(Yh guestFn_destroy_storage)writer ->Y2N writer) ->
Yfmt en ->YiR4 en ->Yfvv en ->Yfvz en ->YiRX en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(Yfw0 en C Account))))))).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbKd QbLR QbLO QbKb QMo QbM7 QbM5 Q9x Qtm QbKc QbKZ QbLQ QaA QgG Qar QaR QG Qaf QJ Qa2 Qci QT QN QU QdZ Qaz Qao QbM6 QbM2 QbM1 QbJ3 QbI8 QaC QeH QbIL QbIN QbIX Qaj QQ Qaa.
Import finite_map.
Import QcU6.
Theorem YiRa input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->YiQW en ->YiQk en ->
(forall u,reached Ycs en(YKJ false)u ->
exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached Ycs en(Yh guestFn_destroy_storage)writer ->Y2N writer) ->
Yfmt en ->YiRX en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YiQX en C Cats)as(Reads&Accounts&Codes).
exact(YiRZ en C Journal Destroy Warm
(YiR8 input ctxt s0 k en D Root Reads Mut)Codes Accounts).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QRO Qqv Qah Qce QaF Qag Qap QbM6 QbIM QbIJ QbPd QbI2 QbI3 Qtm QbI8 Qaa QJ Qao Qaf QG QcR QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0 QaF6 Qav QxK Q7f QbX QZb QXp QbNq Qda QbZ QWM QNs QNJ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT Qer.
Definition YiRb {F}(en:state 64 F):=forall ev msg te count,
YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->
Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached YaY en Ycs entry ->Yg1N en msg/\YiRX entry.

Theorem YiRc input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiRb en ->reached QG.entry_call start YaY en ->
reached YaY en Ycs entry ->Y8 en ->YF en ev ->scratchStart<=w2n ev ->YdS ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->Yd7(w2n addr)(globals en) ->
(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YeW Ycs entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YfBp en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg1O en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(YfkT input ctxt s0 k entry D At
(YiRY input ctxt s0 k entry ev D At Active Low(proj1 Cells)
(fun v V=>YbqJ start en v YvO M(Yae _ _ _ D)Depth Arena
(Yn _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
apply(YfXJ input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(YbpB f Class)as[->|[->|Other]].
- exact(Ybp7 start u q xs b ls rt addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ At Visit)Here Enter High).
- exact(Ybp9 input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(Yg56 input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(Yg57 entry(YP _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End QcUJ.

Module QcUK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.

Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbJ0 QbIX QbJ1 QHu Qcp QQm QY Qdc QbJ2 QacO QbE Qck QaT QbX Qgj Qak QlS Qfi QbHz Qmy Qm6 Qc6 QaI QcR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPh Qe3 Qdk QaM QaF Qce Qqv.

Import QbPk QbPm QcC9 QbI6 QbLT Q6a QbZ Qbn QPK Qbi Qbh QnK QfH Qtm Qa2 Qao QbNq.

Import Qau Qud Qdn QcC7 QuT QbPl QwM QbPj Qdi Qfk Qa7 QaY QA4 QcU5 QbLO QbKb QbKc QbKZ QbI8 QaC QeH QbKd Qaa Qci QHa QaA Qar.

Import QcU6 Qer QbLN QbLP QbLR QbM1 QbJ3 QMo Q9x.
Local Opaque evaluate Yi guestAst.

Import QcU7 QaV Qa2 QcR.
Import panProps.
Import Lia.

 
Lemma writer_clock {F} root(start:state 64 F)lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaO _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End QcUK.

Module QcUL.
Import QcU9 QcUG QcUJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNq QRO Qqv Qah Qce QaF Qag Qap QbZ QbM6 QbIM QbIJ QbPd QbI2 QbI3 Qtm QbI8 Qaa QJ Qao Qaf QG QWM QcR QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0.
Open Scope N_scope.
Local Opaque evaluate.

Import QaF6 Qav QxK Q7f QbX QZb QXp QbNq Qda QbZ QWM QNs QNJ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT Qer QcUK QcU7 QaV QcU6.
Open Scope N_scope.
Definition YYW {F}(start:state 64 F)lower:=forall prep en,
reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep YaY en ->Yy en=Yy prep ->
lower+1<=clock(snd(evaluate(preparation,prep))) ->YiRb en.

Theorem YiRd input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yg5R start(lower+1) ->Y9a start(lower+1) ->
YiQn start(lower+1) ->YYW start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YaO _ _ _ _ ToEntry)as Bound.
destruct(YiQp entry(YiRC entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiRa input ctxt s0 k entry D(Yn _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg5K input ctxt s0 k prep en lower ev msg te count D U P
(Yg5T start(lower+1)M(Yae _ _ _ D)U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End QcUL.

Module Qik.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import QG QJ Qaf Qf8 Qao Qag QaN2 QZL Qc6 QeF QdK QaU QaV QcR QQ Qai.
Local Open Scope N_scope.
Local Opaque evaluate.

 
Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=
forall en r fin,reached QG.entry_call start YaI en ->
evaluate(YaI,en)=(r,fin) ->Yaf r ->c<=clock fin+1 ->
forall site s xs b ls rt,reached YaI en site s ->YN site(strlit "htab_set")xs ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->
forall field h tab key,YDA(set_locals ls(dec_clock s))field h tab key ->
YcPO(set_locals ls(dec_clock s))tab \/Yd7E(set_locals ls(dec_clock s))tab.

 
Definition YiRe {F}(start:state 64 F):Prop:=
forall lower,YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1).

Lemma setter_tables_up {F}(start:state 64 F)c d:
c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia)site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.

Lemma YiT {F}(start:state 64 F)c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c(c+1)ltac:(lia)). Qed.

Lemma setter_tables_untimed {F}(start:state 64 F)c:
YfBs start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
 
Coercion setter_tables_untimed:YfBs>->setter_tables_from.

Lemma YiRf {F} root(en fin s z:state 64 F)r q p:
evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.

Lemma YiRg {F} root(en s z:state 64 F)q p:
reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(YaO _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.

Lemma YiRh {F} root(en fin s:state 64 F)r p:
evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(YaO _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.

 
Lemma call_above_exit {F} root(en fin s:state 64 F)r site f xs b ls rt:
evaluate(root,en)=(r,fin) ->reached root en site s ->YN site f xs ->
QJ.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(YiRf _ _ _ _ _ _ _ _ Run(YbK _ _ _ _ _ _ _ _ _ Hit Here Enter)E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs&_&_&Tick);lia.
Qed.

Lemma timed_setter_frames {F}(start en fin:state 64 F)r c addr:
setter_tables_from start c ->reached QG.entry_call start YaI en ->
evaluate(YaI,en)=(r,fin) ->Yaf r ->c<=clock fin+1 ->
Yd7G en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia)field h tab key Fields).
Qed.
End Qik.

Module QcUM.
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
Import Qvf QBu QbU Qfa Qwr Qab QZ QcR QbPd QZb.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qda Qav QaAc Qa5u Qkw Qwe QqE QiW QbPd QZb QyA QdK QZL Qer.
Definition YiRi {F}(start en:state 64 F):=forall ev rec msg,
reached QG.entry_call start YaY en ->Ypx en ev rec ->
w2n rec+104<=w2n ev ->YdS ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->Yj en ev 112=panSem.Word msg ->Y8 en ->YbpX en ev rec.
End QcUM.

Module QrS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QeC QoI Qdg QkA QaX Qbe QbM QbB Qa4 QaL Qcm Qai QaE QoF Qer Qew QdK QJ Qkt Qcf QN QnX QG Qat Qiv QcK8 Q0o QaR Qcy Qan Qzg QlZ Qpu QHC.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.


Lemma YiRj {F}(P:state 64 F->Prop)head x:
live_history P head x ->live_history(fun u=>P u/\live_history P head u)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_packet {F}(start:state 64 F)bs tx msg fence first x:=
Yuw start x/\Yr5 x msg/\YrT x bs tx msg fence first/\Yt6 x.

 
End QrS.

Module Qie.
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

Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition YhP(x:state 64 F) :=
forall ev rec tail,YaK x ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first x((ev,rec)::tail).
Definition Yrk(x:state 64 F) :=
Yuw start x/\Yr5 x msg/\YrT x bs tx msg fence first/\Yt6 x/\
YhP x.
End Protected.

 
Lemma YiRk(start x a u y:S)root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
nested_frames root stack((ev,rec)::tail) ->spill_chain x ev rec((ev,rec)::tail) ->
launch_chain start x root rec stack ->xinv ev rec tail l u ->Yeb a u ev rec ->
YfC bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) ->
YhP bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(Yhg u y root stack ev rec tail l Nest(f_equal(@Yy _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:Yeb x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey&Cy&_).
destruct(YUV start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp&_).
intros e r rest(E' &R' &C').
unfold YF in Ey;rewrite Ey in E';injection E' as<-;rewrite Cy in R';injection R' as<-.
pose proof(Yls y ev rec _ Sp _ C')as Eq;injection Eq as<-.
exact(Yh2 bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.

Theorem YiRl input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
YhP bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaK a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaK;rewrite G;exact(conj E(conj Cur(Yip x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yia start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yko x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
pose proof(YiLZ input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first
D Site Price Fetch Ma Nest Xa Call Before After Ra Ca(YEm x a Entry Order)
(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)))as Su.
destruct(YAN x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEm x a Entry Order)as Ord.
pose proof(fun Q=>Yi1b input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step(Yi1V msg)(conj(Yyo x a msg Entry Old)Ord))as(Xu&Obs&_).
exact(YiRk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs Su).
Qed.

Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yrk start bs pl rows n bo arr tx log buf msg fence first.
Definition Y99(Live:S->Prop):=
forall x,live_history Live head x ->Yao Yar x=true ->
lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition YiRm(Live:S->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
(YbS(dec_clock x)y j ->YhP bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->YhP bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(lower<=clock head ->Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 head)) ->
Y99 start head lower bs tx msg fence first Live ->
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
forall z,live_history Live head z ->Yao Yar z=true ->lower<=clock z ->
YhP bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qcm.YeQ x Enabled)as(w&Guard&NZ&Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full&Stack&Owner&Order).
assert(Old:Yrk start bs pl rows n bo arr tx log buf msg fence first x)
by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaN YI YV(dec_clock x))as(j&W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous(Ly On)Old)as(Clean&Other).
destruct(classic(YbS(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(YnJ _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(YlR _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
destruct(classic(YeJ a op))as[Price|Rest].
+exact(YiRl input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Price Fetch Call Before After Old).
+exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.

Theorem YiRn input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(lower<=clock head ->Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 head)) ->
Y99 start head lower bs tx msg fence first Live ->
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
YiLQ start head lower bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(YiLV start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(YXU input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D At Before After Seed Packets Steps z History On Time).
Qed.

Theorem YiRo input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
cut<=clock head+1 ->Yne head ->Y3Q head ->YIg head ->
(Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head) ((ev,rec)::tail)) ->
Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(YfFy start(Yc4 head)Root
(Ye1H input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(Yi1N head msg Root Seed)|]].
2:{ split;[|exact(conj(Yi1P head Root Seed)Head)].
destruct Bank as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Head ev rec tail(conj E(conj Cur Spill)))as((ws&item&_&_&_&Tables) &_).
exact(Yi1c head bs tx msg fence first _ Root Seed Tables). }
refine(YfSz start(Yc4 head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e&r&tail&root&stack&Exec&_).
pose proof(proj1 Exec)as(A&C&_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;rewrite Cur in C;injection C as<-.
destruct(Seed ev rec Ev Cur)as(l&Packet&Place&Slot&_).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End Qie.

Module Qtd.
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
Import Qir Ql7 QcM QgZ Qar QY Qah QT7 Qbe QbY QaT Qa9 Qmz Qbk Qaf QJ Qcd QlZ Qie QyB QhH Q8O QN Qaq QG Qaz Qaxk.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_setup:
Ye7 Yd3 YeYT YeYS Yca=false.
Proof. vm_compute;reflexivity. Qed.

Lemma YiRp input ctxt s0 k sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yca sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
Ya9 start ws/\exists kb,
FLOOKUP(globals sys)Yee=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(Yfa8 input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
exists key;split;[|rewrite Other in Ws;injection Ws as<-;exact Room].
rewrite(proj2(Yak _ _(proj1(proj2(proj2 evm_startup_checks)))Yem st _ sys Cs eq_refl From));exact Named. }
destruct(Y5l input ctxt s0 k st D Visit)
as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.

Local Opaque guestAst Yi.

Theorem YiRq input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yca x ->
YaK x child rec frames ->w2n bs<=w2n log ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
exists ws kb,Ya9 start ws/\
FLOOKUP(globals x)Yee=Some(ValWord kb) /\
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ x((child,rec)::frames)).
Proof.
intros D start builder Site C Before(Full&Floor&Own&Order&Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws&item&Loc&Placed&Cache&Group).
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(YiRp input ctxt s0 k x ws D Site Name)as(Work&kb&Key&PW).
pose proof(YlF bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child0&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YnP ws item b len ->
w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(YQV x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(YIT x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _
(proj2(proj1(Yia start x bs tx msg fence first Full Floor Own))child rec frames C)Before _).
- destruct Own as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(YO2 x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YU;lia.
+intros b len R;specialize(Band b len R);unfold YU;lia.
Qed.
End Qtd.

Module QrQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qe7 Qk0 Qjj BBCopy QtI QqV Qqk Qdg Qau Qb3 Qaj Qs2 QQ Qai QtJ Qe4 Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Lemma YiRr input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->
YiBd start lower ->YiBb start lower ->YgBv start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(YNI a(w2n op)))as[Light|Heavy].
{ apply(Yg7E _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(YiGP input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W
pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold YNI.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(YiAn(dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold YiAk in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x))).
{ intros([E|I] &C);[apply Heavy;unfold YNI;assert(Ca:Yd8 a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;left;exact I.
+intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;right;exact I.
+intro C;apply Heavy;assert(Ca:Yd8 a)by exact C;unfold YNI;tauto.
- exfalso;apply Heavy;unfold YNI;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(classic(YbR start y))as[Done|Missing];[exact Done|].
refine(YiAB _ x a y lower M(Qau.Yae _ _ _ D)U P Cut Site eq_refl _ _ Bx _).
+rewrite Body,Ey;exact(N.le_refl _).
+pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I
ev rec tail root stack Chain(Yer x a ev rec eq_refl Current)Nest Buf)as[Keep|(Pub&_)].
*exfalso;apply Missing;apply(Yg7E _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0&R0&_) &_);pose proof Ex as((V&R&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
*rewrite Ey;exact Pub.
Qed.

Import Qrt.
Lemma YiRs input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->
YBk start lower ->YAv start lower ->YiBb start lower ->
YgBJ start lower/\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(YiGQ input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(YiRr input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(Yi9y input ctxt s0 k lower D M U P Warm(YiA7 _ _ Cr))as Fields.
pose proof(Yi9b _ _ M(Yi9e input ctxt s0 k lower D M U P
(Yi9l _ _ M Fields)))as W4.
pose proof(YiBA _ _(YiBC _ _ _ Core))as B1.
pose proof(YiF4 _ _ Paid)as G2.
split.
{ exact(Yi6W input ctxt s0 k lower D U P(Yi6c _ _(Yi7y _ _ B1))Warm
(Yi82 input ctxt s0 k lower D U P B1 Warm G2
(selected_call input ctxt s0 k lower D U P B1 Warm G2
(Yi97 input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold YnS in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(Yi6V input ctxt s0 k lower D U P(Yi6c _ _(Yi7y _ _ B1))Warm
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi81 input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi83 input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi96 input ctxt s0 k lower D U P Warm W4
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End QrQ.

Module QkR.
Import QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YiRt(start:state 64 HostMemory.HostMemory)lower:=
forall head x y,reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<clock y ->YqX head(clock y) ->YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
YgFw(dec_clock x)y j ->YBs y base/\YEx x y credit.




Definition YiRu(start:state 64 HostMemory.HostMemory)lower:=
forall head x,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->lower<clock x ->YgDA x.

 



Lemma YiRv(head:state 64 HostMemory.HostMemory)low high:
low<=high ->YqX head low ->YqX head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.

Theorem YiRw input ctxt s0 k lower cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=cut ->YiRt start lower ->YiRu start lower ->
forall head,reached QG.entry_call start driver head ->
YlJ(Qcm.Yc4 head) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut<clock x ->YbR start x) ->
YqX head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(YaE _ _ _ _(Yck head y
(QbB.prefix_next head x y Past On Run)));lia.
- pose proof(YgCz head(c+1)Seed(IH(c+1)ltac:(lia)ltac:(lia)))as Prev.
refine(YgD2 start head lower c M(Yae _ _ _ D)Root U P ltac:(lia)
(fun x Past On Time=>Banks x Past On ltac:(lia))_).
refine(YgFz input ctxt s0 k head c D M Root
(fun x Past On Time=>Blocks head x Root Past On ltac:(lia))_).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia)
(YiRv head(c+1) (clock y)ltac:(lia)Prev)Bank Arena base credit Meter Cap j Work Pending). }
exact(YgCz head cut Seed(Go(clock head)cut ltac:(lia) (N.le_refl _))).
Qed.

 
End QkR.

Module QvY.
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
Import Qir Ql7 QcM QgZ Qar QY Qah QT7 Qbe QbY QaT Qa9 Qmz Qbk Qaf QJ Qcd QlZ Qie QyB QhH Q8O QN Qaq QG Qaz Qaxk QcE QjL QaL QbB Qa4 Qcm Qc8 Qae Qtd QQ Qaa Qdm QfV QoI.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_block_setup:
Ye7 Yd3 YeYT YeYS Yca=false.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YiRx input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yca s ->YgDA s.
Proof.
intros D start Root.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _ C _ _ Visit)as Cs.
destruct(YcTC input ctxt s0 k st D Visit)as(hp&_&Hi&bs&tab&B&_&_&Gap&End&_).
exists bs;split.
- rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B.
- change(w2n Yz)with scratchStart in Hi;lia.
Qed.
End QvY.

Module QvZ.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau Qap QdO QaL QaF Qaa Qac Qbe QaX Qro Qh9 Qcy Qa4 QbB QKL QkA QL9 Qk1 Qqm Qcg Qcz Qav Quj Qnc Qda QcO QwM Qg7 QI2 QgN QgH Qd4 Qam QZ Qak QQ QbF Qbn QPK Qab QbE QaG QaK.
Import Q0x QdK QbM Qayi Qd8 QaiO QN6 Qdl QbT Qao QnP Qc5A Qde ProtectedGlobal Qa3 QaY Qat QaE Qdk.
Import lemmas.
Import QBu QbU Qwr Qd9 Qsg QxS QY QN QT Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN Qa3 Qdh QF9 QFR Qgn Qf4 Qd3 Qi8 Qjv QbY Qbn QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.
Import Qbz QaAJ QaRJ QaJ Qa5B QaRI QNg Qdk Qat QaE QbZ QnO Qgy QaU Qt7 Qag Qeh Qay QI2 QdG QcZ QbT QlL QwJ QdP Qbq Qbg QcD Q1l QaM Qao Qbw Qiu Q0x QdK QbM QlN Q6b Qiy Qd3 Qayj QqT Qff Qd8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiRy {F}(s:state 64 F)ev:=Yj s ev 32=panSem.Word(n2w 0).
Lemma YiRz {F}(s t:state 64 F)ev:Yy t=Yy s ->YiRy s ev ->YiRy t ev.
Proof. intros E L;unfold YiRy,Yj in*;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma YiS0 {F}(s t:state 64 F)ev:(forall i,YmJ i ->Yj t ev i=Yj s ev i) ->
YiRy s ev ->YiRy t ev.
Proof. intros K L;unfold YiRy;rewrite K by(unfold YmJ;auto);exact L. Qed.



Lemma YiS1 {F}(s t:state 64 F)child rec ret:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH child ->w2n rec+104<=w2n child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YiRy s child ->YiRy t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(YdAB s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold YiRy,Yj in*;rewrite Fields by auto;exact P.
Qed.

 
End QvZ.

Module QcUN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ QN QJ QazK QAN Qf8 QUx QPY Qa9f QqR QZ Qce QlI QaK QaG Qbq Qbw QaF Qak Qbn Qap ProtectedGlobal Qah QY QU Qab QadM QbF QbX Qac.
Open Scope N_scope.
Local Opaque evaluate Yi YaI.
Lemma YiS2 {F}(en:state 64 F)ev rec a:
Yjf ev rec[] ->scratchStart<=w2n rec ->
List.In a(YbOD ev rec) ->
scratchStart<=w2n a/\forall i,List.In i[48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros((Floor&Roof&Align) &Gap&Tail)Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i[<-|[<-|[<-|[]]]]E;apply(f_equal w2n)in E;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiS3 {F}(en:state 64 F)ev rec msg cap:
mapped en ->Yjf ev rec[] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->
forall q,Yebz q=true ->YdW YaI en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn[Yebz]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(YJ5 _ _ _ _ _ Run Flow)as ->.
destruct(YcLm _ _ s t Run)as(dst&v&m&Dest&V&_).
pose proof(proj2(Ybj s t _ _ Run))as Gl.
apply(YbOE s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(YiS2 en ev rec a Geo Low InA)as(Floor&Apart).
unfold YbRK in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as(w& ->).
apply(proj2(proj2(YbH s t _ _ dst w Dest V Run))).
exact(proj1(YbRB en s ev msg a _ _ dst(ValWord w)C Ev
(Ycf en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link Ext Floor At Msg Dest V)).
- destruct(YKg Y2L Yn3 dispatch_frame_nested YaI
FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Frm v V)as(w& ->).
apply(proj2(proj2(YbH s t _ _ dst w Dest V Run))).
destruct(YbRG _ _ Frm)as(i&Inside&Da);rewrite Da in Dest.
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s(Yfn(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(Ydx s _ ev i(eq_trans Same Ev))in Dest;injection Dest as<-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End QcUN.

Module QcUO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qda QU6 Qdk Qnc Qg7 Qaf QaF3 Qao QJ QN QG.

Open Scope N_scope.
Local Definition YiS4:=strlit "cur_cont".
Local Definition YiS5:=enabled(YFd YiS4).

Local Example depth_record_frame_checked:
forallb(entry_ok YiS4 YiS5)(functions guestAst)=true/\
keeps_key YiS4 YiS5 YaY=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YiS6 {F}(start entry caller:state 64 F)site args:
code start=Yi ->
reached QG.entry_call start YaY entry ->
reached YaY entry site caller ->YN site(strlit "compute_jumpdests")args ->
Ybpc(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(YP _ _ Code _ _ At)as EntryCode.
destruct(YES start entry Code At)as(_&rec&Current&Cap).
destruct depth_record_frame_checked as(Table&Body).
pose proof(proj2(Yak YiS4 YiS5 Table YaY entry _ _
EntryCode Body LocalVisit))as Same.
assert(Observe:Ybq8 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold YiS4 in Same.
exists rec;split;[now rewrite Same|].
exact(YbqD entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End QcUO.

Module QcUP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import QcUO Qa5u QaEx QaAc Qkw Qwe QqE QZ Qap Qdd QbY Qa9f QqR QQ Qbn QJ QN Qac Qab QG Qdk Qf8 Qaa Qao Qbw Qnc Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiS7 {F}(start depth en:state 64 F)ev rec cap:
mapped start ->reached QG.entry_call start YaY depth ->
reached YaY depth YaI en ->Yjf ev rec[] ->
forall site args,YN site(strlit "compute_jumpdests")args ->
YcE YaI en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Depth Visit))as Ms.
destruct(YiS6 start depth s site args(proj1 M)Depth Visit Here)as(actual&Cur&fp&sp&Fp&Sp&Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as<-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
exfalso;exact(Ym7 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t ex(proj1 Ms)Run). }
destruct(YbUv s t args b ls rt v Ms Enter Run)as(len& -> &Len&Fit).
destruct(Y2z(set_locals ls(dec_clock s))t len fp sp v(proj1 Ms)Len Fit Fp Sp(proj1 Range)Run)
as(bm&_&_&End&Globals&Keep).
apply(YbOE s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcUP.
