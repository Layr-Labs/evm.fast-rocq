From Candidate Require Import ProofBatch0094 ProofBatch0084 ProofBatch0093 ProofBatch0009 ProofBatch0054 ProofBatch0069 ProofBatch0124 ProofBatch0120 ProofBatch0089 ProofBatch0057 ProofBatch0000 ProofBatch0043 ProofBatch0047 ProofBatch0051 ProofBatch0067 ProofBatch0086 ProofBatch0073 ProofBatch0080 ProofBatch0016 ProofBatch0082 ProofBatch0023 ProofBatch0014 ProofBatch0005 ProofBatch0126 ProofBatch0076 ProofBatch0062 ProofBatch0081 ProofBatch0066 ProofBatch0123 ProofBatch0018 ProofBatch0090 ProofBatch0095 ProofBatch0027 ProofBatch0028 ProofBatch0022 ProofBatch0036 ProofBatch0007 ProofBatch0024 ProofBatch0077 ProofBatch0085 ProofBatch0059 ProofBatch0003 ProofBatch0013 ProofBatch0102 ProofBatch0103 ProofBatch0127 ProofBatch0079 ProofBatch0004 ProofBatch0092 ProofBatch0020 ProofBatch0063 ProofBatch0096 ProofBatch0083 ProofBatch0042 ProofBatch0012 ProofBatch0015 ProofBatch0037 ProofBatch0060 ProofBatch0035 ProofBatch0001 ProofBatch0045 ProofBatch0065 ProofBatch0100 ProofBatch0099 ProofBatch0055 ProofBatch0091 ProofBatch0121 ProofBatch0088 ProofBatch0074 ProofBatch0056 ProofBatch0044 ProofBatch0097 ProofBatch0101 ProofBatch0026 ProofBatch0046 ProofBatch0049 ProofBatch0064 ProofBatch0119 ProofBatch0053 ProofBatch0058 ProofBatch0122 ProofBatch0019 ProofBatch0006 ProofBatch0108 ProofBatch0070 ProofBatch0110 ProofBatch0098 ProofBatch0011 ProofBatch0075 ProofBatch0033 ProofBatch0109 ProofBatch0078 ProofBatch0071 ProofBatch0072 ProofBatch0106 ProofBatch0038 ProofBatch0034 ProofBatch0052 ProofBatch0125 ProofBatch0087 ProofBatch0118 ProofBatch0107 ProofBatch0030 ProofBatch0061 ProofBatch0068 ProofBatch0039 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qc7d.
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
Import Qkh QcH Qos Qf3 QDP QY QaD QlC Qi0 QgK Qh0 QaR QN Qaq Qar Qaz Qa4 QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YkXR {F}(s t:state 64 F)bs tx msg :=
forall ws item,YaA s ws item ->Yb7 s ws bs ->YsB bs tx msg item ->
YaA t ws item /\Yb7 t ws bs.

Definition YfyJ {F}(s:state 64 F)bs tx log msg fence first a:=
(exists owns b len,YZ s bs tx msg fence first owns /\
owns b len /\w2n(YE bs)+64<=w2n b /\
YS log YH b len /\YA b len a).

Definition YhTc {F}(s:state 64 F)bs tx log msg fence first a:=
(exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
w2n ws<=w2n a /\w2n a+8<=w2n bs) \/
YfyJ s bs tx log msg fence first a.

 
Theorem watched_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
YeG s t bs tx msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhTc s bs tx log msg fence first a ->memory t a=memory s a) ->
YkXR s t bs tx msg.
Proof.
intros((ws & item & Gaps & Place & Cache & Tables) & Loc & _)Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more & Rt & Sub).
destruct Rt as(stop & _ & _ & _ & Pt & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Loc _ _ Cache).
pose proof(YkR s _ bs _ Cache Place)as(_ & Span).
destruct Cache as(hp & H & A & Max & Low & R).
pose proof R as(Bind & (_ & Slot) & _ & Room & Ready).
split.
- assert(Frame:YbR t hp ws item).
{ refine(Yh4 s t hp hp ws item R(N.le_refl _)G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold YA in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+ pose proof(Ytb _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold YA in Cell;lia].
+ right;eexists;exists b,len;exact(conj Tables(conj(or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B & WordAt & Size & Old & Base & Width & Wide & Min & Ak & An & Ao & End & Shape).
do 11(split;[assumption|]);split;[|exact Shape].
assert(Last:more(array_order(table_arrays_at item)) ((YcT(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrp s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End Qc7d.

Module QaLt.
Import Qfq.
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
Import QaGY QCE Qa9C QY QlJ QFB Qy3 QEK Qp7 QaK Qap QuH QGB QaD QQ Qab Qcf QJ Qag QA1 QN QG.
Import QcC QaO Qeu.
Import Qkh QaH9 Qi0 QgK QcH Qh0 QeX QjA Qas QeJ QbS Qb8 Qgw.
Import QbTR Qaz Qaq.
Import Qc7d QZ6 Qah Qig.
Import QoU.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YeXL input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
Yau s ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
(forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=fun y:state 64 HostMemory.HostMemory=>forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory s a).
assert(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y _ Mem Old ws Bind a L U;rewrite Mem;[exact(Old ws Bind a L U)|].
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ exact(conj(proj1 Result)(proj1(proj2 Result))). }
refine(Y6d Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yddu start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M Hit Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry & _ & Same & St).
split;[exact Ry|split;[|exact St]].
intros ws Bind a L U;rewrite Same;[now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s)|].
pose proof(proj2(YbFT input ctxt s0 k s ws kb D Site Bind Key)).
pose proof(proj1 Order).
split;[right;lia|split;[left;lia|split;[lia|]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem YgOQ input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
w2n log+YH<=w2n tx ->Yau s ->
eval s Yan=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ t p b len ->YcJ s p b len) ->
(forall a,YfyJ s bs tx log msg fence first a ->memory t a=memory s a) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\YqD s t.
Proof.
intros D start M Site After Links Fetch Run Move Nest X Reserved0 Old Back High.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec(proj1 X))as Low.
refine(Yfbi s t bs pl rows n bo arr tx log buf msg fence first _ _
Old _ Move _ _).
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(watched_cache s t bs pl rows n bo arr tx log buf msg fence first _ Old Move _ Dom Byte _).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)
(proj1(path_mapped _ _ _ _ M Site))eq_refl _ _ Run).
+ intros a[(ws & Bind & L & U)|Above];[|exact(High a Above)].
destruct Old as(_ & _ & _ & address & lo & prior & _ & R & Fl & _).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(items & Prev & _).
exact(proj2(YeXL input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links Prev Fetch Run)ws Bind a L U).
- intros address lo items R.
exact(proj1(YeXL input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links R Fetch Run)).
- intros _ p r I b len Part;split;[exact Reserved0|exists p,r;exact(conj I(Back p r I b len Part))].
Qed.
End QaLt.

Module QxE.
Import Qsv QdM QTD.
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
Import Qig Q3j QHw QPb QvN Q4W QaGY QCE Qas QT Qah QU QRN QeO QfF Qce Qp7 QaK QbF Qap QaE QaD QaV QQ Qbp Qab QaH Qcf Qao QJ QaW Qac Qni QiU QN Qar QEZ Qatl Qa3 Qay Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Local Abbreviation Step:=(@YBa F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Local Abbreviation Same:=(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After).
Definition YccQ(x:state 64 F):=Step x /\account_snapshot s x bs tx.
Lemma YdcY(x y:state 64 F):Yl y=Yl x ->YccQ x ->YccQ y.
Proof.
intros E(Sx & Snap);exact(conj(Same x y E Sx)(YdM s x y bs tx E Snap)).
Qed.
Lemma YhiD(x y:state 64 F):
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
YccQ x ->account_snapshot s y bs tx.
Proof.
intros D B Keep(((prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) & Snap).
refine(Ycb s x y bs tx Snap
(Y3D x y bs pl rows n bo arr tx log builder msg fence first _ RM(fun _ _ W=>W)D B _)).
intros a _ End _ _;exact(Keep a End).
Qed.

Definition YbRM main(start:state 64 F)lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z /\account_snapshot x z bs tx.

Theorem tracked_return main(start t:state 64 F)lower ev rec:
mapped start ->Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Step s ->YbRM main start lower ->
evaluate(Yz,s)=(None,t) ->YccQ t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->YccQ y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YbdW h y ev YccQ r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Data Inv;split.
+ exact(YafG bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z Data(proj1 Inv)).
+ destruct Data as(_ & D & B & W);exact(YhiD x z D B W Inv).
- intros site f args x p ls rt v z Name At Here(Px & Snap)Call0 Eval Time0.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px Call0 Eval Time0)as(Post & Next).
exact(conj Post(Ycb s x z bs tx Snap Next)).
- exact(YdcY s h Eq(conj Seed(Yja s bs tx))). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yapf)by(right;now left).
set(Q:=fun y:state 64 F=>YccQ y /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y).
set(en:=YaY s(n2w op)).
pose proof(Yis main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[exact(YdcY x y SF W)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl s ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(YdcY z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(YdcY last t Fin).
pose proof(YdcY z entry eq_refl Qz)as Entry.
split;[|exact(YhiD entry last Dom Be(fun a End=>Words a ltac:(lia))Entry)].
destruct Entry as((Rows & Place & Cache) & _).
split.
+ apply(YaZC bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last Ymd _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros;apply Words;lia.
+ split.
{ refine(YgX entry last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia. }
refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
* intros key I;apply Keys;apply in_or_app;now left.
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
* intros;apply Words;lia.
Qed.
End Layout.
End QxE.

Module QcwE.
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
Import Qkh QcH QbeI Q4W QfR Qas QeJ QzN Qp7 QoU Qcc Qp1 QbS Qa0o Q3O QqV Qmz QGU Qi0 QB7 Qiv QmP Qaq Qar Qad.
Import Q2T.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YitJ(s t:S)ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb:
let frames:=(ev,rec)::tail in let builder:=BuilderKeyBuffer buf in
YaK s ev rec tail ->nested_frames root stack frames ->
xinv ev rec tail l s ->Yo s hp ->
YrE s msg ->Yrv s bs tx msg fence first ->YtQ s ->
YeG s t bs tx msg fence first ->
YaUR s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames) ->
(forall item address inner,
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall q,List.In q inner ->Yat(fun b len=>YnT s frames b len \/YnD ws item b len)q) ->
(forall b len,YnT s frames b len ->forall c k,YV item c k ->YS b len c k) ->
Yn8 t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t frames /\YqD s t.
Proof.
intros frames builder C N X Ptr Floor Owner Order Move Headers Post
(_ & item & address & inner & Pl & Gaps & Loc & High & Rows & Sep)Step.
destruct(Step item address inner Pl Rows Sep High)as(Pt & Next).
split.
2:{ refine(Ychj s t ws item item(proj1(proj2 Pl)) (proj1(proj2 Pt))_).
intros base Top b len _ _ _ Clear;exact Clear. }
destruct(Yeon s t ev rec tail l root stack bs tx msg fence first hp C N X Ptr Floor Owner Order Move Headers Post)
as(_ & (owns & R & All) & _).
pose proof X as(_ & (_ & Tl & _) & _).
destruct Post as(Xt & _ & Obs).
pose proof(proj1(proj1 Xt))as St.
pose proof(YaMS s t ev rec tail root stack C N St Obs)as Ct.
destruct Headers as(Del & Log).
assert(Back:forall b len,YcJ t ev b len ->
YcJ s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q & c & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c;auto 8|now right]. }
assert(Old:YLx s(fun b len=>YnT s frames b len \/w2n hp<=w2n b)).
{ intros e r rest Ch p v I b len Item;left;exact(YbDS s ev rec tail C e r rest Ch p v I b len Item). }
assert(Carry:YLx t(fun b len=>YnT s frames b len \/w2n hp<=w2n b)).
{ refine(YbvF s t ev rec tail root stack _ C N Tl Old St Obs _).
intros b len P;destruct(Back b len P)as[A|Fresh];[left;exists ev,rec;split;[left;reflexivity|exact A]|now right]. }
refine(Ydbs t bs pl rows n bo arr tx log buf msg fence first frames ws kb(YnT t frames)_ _).
2:{ intros p r I b len P;exists p,r;auto. }
split.
{ refine(Yd8 t bs tx msg fence first _ owns R _).
intros b len(p & r & I & P);exact(All ev rec tail Ct p r I b len P). }
exists item,address,inner;refine(conj Pt(conj Gaps(conj Loc(conj _(conj Next _))))).
- intros b len(p & r & I & P)c k Seg.
destruct(Carry ev rec tail Ct p r I b len P)as[A|Fresh];[exact(High b len A c k Seg)|right].
pose proof(proj1(proj2 Pl))as(h & H & _ & _ & Min & Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(N.le_trans _ _ _(proj2(proj2(Ykw s hp ws item Min Ready c k(or_intror Seg))))Fresh).
- intros q I b len c k[ (p & r & Hit & P)|Watch]Seg;[|exact(Sep q I b len c k(or_intror Watch)Seg)].
destruct(Carry ev rec tail Ct p r Hit b len P)as[A|Fresh];[exact(Sep q I b len c k(or_introl A)Seg)|right].
destruct Rows as(_ & (_ & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner q Ext I h old fresh warm Lay))as Rq.
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(N.le_trans _ _ _(YOw s hp q c k Rq Seg)Fresh).
Qed.
End QcwE.

Module QcMj.
Import QaqX QdM QZ QY.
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
Import QcH QbOX QaBF QvN QGm QDP Qas QoU QaD Qj8 QdL Qsv QeX QaG QmP QaR QN Qaq Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Lemma YgkK {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
memaddrs t=memaddrs x ->be t=be x ->
(forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a) ->
account_snapshot x t bs tx.
Proof.
intros(_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Gr & _)Dom Byte Keep.
refine(Ydaa x t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply Keep;left;left.
unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Gr row InGroup))|].
intros b len a Part Cell;apply Keep;left;right;right;right;exists row,b,len;auto.
Qed.

 
Theorem Yj10 {F}(s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L
(X:word 64->N->Prop)cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=@YBa F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n log+YH<=w2n tx ->
(forall q,List.In q L ->Yat(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YV item c k ->YS b len c k) ->
Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcJ s ev base len /\w2n msg+176<=w2n base /\
exists owns,YZ x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->Step t /\account_snapshot x t bs tx.
Proof.
intros builder Step After SepRows SepCache(Rows & Placed & Cache)Ptr Pt Al Span Dom Byte Keys Owned Frame.
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Base & Woff).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ysq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YA in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold YA in J;lia].
destruct(YaZf x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YZk x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YZk x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YZk x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split;[|exact(YgkK x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(YclP x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;apply Keys;cbn in I|-*;tauto.
+ intros a[[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold Y5W,YhQ;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(YOw x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YA in Cell;lia|].
intros d size Hit.
pose proof(SepRows r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YS in Clear;unfold YA in Cell;lia.
- split.
{ apply(YgX x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a _ Low;apply Frame;[lia|];intros b k U;destruct(Owned b k U)as(_ & Above & _);lia. }
split.
+
pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold Yo in Hp,H0;rewrite Hp in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yh4 x t hp top ws item C0(proj1 Span)_ Dom Byte _).
* apply Keys;cbn;tauto.
* intros base len a R W.
destruct(Ykw x hp ws item Low C0 base len R)as(_ & _ & End).
unfold YA in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc & Above & _).
destruct R as[(-> & ->)|Seg].
-- lia.
-- pose proof(SepCache d size Alloc base len Seg)as Away;unfold YS in Away;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcMj.

Module QcMk.
Import QdM.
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
Import Qay7 QaEg QbYl QHw Qb9 QdP QcA QY QT Qa2 QBm Qce QoU Qap Qf7 QaE QaD QBT QQ Qh3 Qab Qbq Qao QJ Qsv QcMj QeX QjA QN Qaq Qar QhU Qa3 QcZ Qhz Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YfNL {F}(s h x t:state 64 F)pl rows n bo arr log buf address lo kb ws item L ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=@YBa F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall q,List.In q L ->Yat(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YV item c k ->YS b len c k) ->
Yb1 s x bs tx msg fence first ->Q x ->
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Q t /\account_snapshot x t bs tx.
Proof.
intros Q Before After SepRows SepCache Pres Old M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:Yo y cursor)by exact P.
destruct(YF6(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(FromY:Q t /\account_snapshot y t bs tx).
2:{ exact(conj(proj1 FromY)(Ycb x y t bs tx
(YdM x x y bs tx eq_refl(Yja x bs tx))(proj2 FromY))). }
refine(Yj10 s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(Yef s ev)cursor top
After SepRows SepCache(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y eq_refl Old)
Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ exact(YbD _ _(Ybw(strlit "journal_n")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "journal")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "journal_cap")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "ws")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya1 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(YbFv s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QcMk.

Module Qai2.
Import Qatf QdM QTD QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe QjY QaCM Qbdq Qiw Qas QT QU Qan QaK QZ Qaj QaD Qhk QQ QbZ QbS Qab Qai Qao QJ Qcn Qsv QSZ Qaa QN Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yd9Y input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\QdM.account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
destruct(YdPo input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_introl(conj Kp Kb))eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(YaIP input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(Yclp input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ refine(Ycb en x _ bs tx
(YdM en en x bs tx eq_refl(Yja en bs tx))_).
refine(Ycb x y _ bs tx Sxy _).
lazymatch goal with |- account_snapshot y ?st bs tx=>refine(YdM y last st bs tx eq_refl _)end.
refine(Y3D y _ bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YafG bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem YitX input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z /\QdM.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yd9Y input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w ws item items
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Run)as(Z & Snap).
exact(conj Z(Ycb x y z bs tx
(YdM x x y bs tx eq_refl(Yja x bs tx))Snap)).
Qed.
End Qai2.

Module QclT.
Import QdM QZj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QhC QaZ8 QJ3 QeD Qb9 Qiw Qas QT QU Qan QaK Qaj QaD Qhk QQ Qa6 Qsk Qn5 Qab Qai Qao QJ Qcn Qac Qsv Q0T Qnu Qaa QN Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yeos input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->Ycx bs tx msg fence first o ev ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z /\QdM.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(Y8K input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
destruct(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rows & Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true y tx key /\ YeJ y bs key \/
YeR y tx 8 20 key /\YeR y bs 72 20 key).
{ destruct Key as[Sep|New].
- assert(Mode:YdQ y bs tx key).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
left;exact(YfL y bs tx key(proj2(proj2 I))Mode).
- right;exact(YkJ y bs tx msg fence first key
(Yb2 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
destruct(YbXZ input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v ws item kb
D M0 Sys Path U P(conj Cache Rows)Before After Sponge Work Mode A Run Bound)as(Next & Live).
split;[exact(conj Live Next)|].
refine(Ycb x y z bs tx
(YdM x x y bs tx eq_refl(Yja x bs tx))_).
refine(Yewb input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge I key _ A).
destruct Key as[Sep|NewKey];[now left|right].
exact(Yb2 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)NewKey).
Qed.
End QclT.

Module QcMl.
Import QdM Qajh.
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
Import QjY QaCM QaIs QbOD Qas QY QT QU QcK QZ QaD QQ QbS Qab Qao QJ Qsv QnA QN Qar Qa3 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(items:list table_instance).
Local Abbreviation Step:=(@YBa F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YfPD(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z /\QdM.account_snapshot x z bs tx.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
destruct(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rs & Cs).
split.
2:{ exact(Ycb x y z bs tx
(YdM x x y bs tx eq_refl(Yja x bs tx))
(YfhP y z ev bs pl rows n bo arr tx log builder msg fence first a _ v
Fr RM Mx Act S168 S152 Key Run)). }
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(Yhnj y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End QcMl.

Module QQS.
Import QxE QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QeD Qas QT Qan QaK QaD QQ Qa6 Qab Qai Qao QJ Qcn Qac Qai2 Qsv QclT QcMl QN Qar Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Cases.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb ws:word 64)
(item:table_instance)(items:list table_instance).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Definition Yclf lower f:Prop:=
forall h site args x body ls rt v z,reached Yz s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z /\account_snapshot x z bs tx.

Theorem YfPA input ctxt s0 k root stack ev rec tail l a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
mapped s ->Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->
Yclf lower(strlit "move_ether") ->
Yclf lower(strlit "emit_transfer_log") ->
Yclf lower(strlit "htab_set") ->
YbRM s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Yz s lower.
Proof.
intros D start Sys U P Floor Before After Cache M B Loc Order Move Emit Del.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YfPD s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YitX input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old).
- exact(Yeos input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Move h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Del h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Cases.
End QQS.

Module Qa9Y.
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
Import QjY QaH2 QHw QayS QaE7 Qax4 QaA9 QaFF QeD Qb9 QGm Qa8w Qiw Qas QY QT Qah Qce Qan QoU QaK Qf7 QaE Qaj QaKk QaD QQ Qa6 QbS Qab Qai QJ QcMk QQS Qaa QmP QN Qaq QdY Qar Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YfPB input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
Yjs s bs tx msg fence first ev ->
(forall q,List.In q items ->Yat(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YV item c k ->YS b len c k) ->
reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yclf s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "htab_set").
Proof.
intros D boot main builder Log SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Yav9 input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YYt input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YfNL s h x z pl rows n bo arr log buf address lo kb ws item items ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End Qa9Y.

Module Qccv.
Import QcMj QdM.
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
Import Qig QcH QbeE QaFT QcaT QbOX QbzR QaCL QaBF QvN QGm Qa63 QDP Qas QY QT Qah Qa2 QoU Qap Qf7 QaE QaD QdL QQ Qab QJ Qsv QmP QN Qaq Qar QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Theorem YizV input ctxt s0 k(s:state 64 HostMemory.HostMemory)x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
w2n log+YH<=w2n tx ->
Yjs s bs tx msg fence first ev ->
(forall q,List.In q L ->Yat((YcJ s ev))q) ->
(forall b len,(YcJ s ev)b len ->forall c k,YV item c k ->YS b len c k) ->
YYk s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t /\account_snapshot x t bs tx.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Res SepRows SepCache Pres(Rows & Placed & Cache)Run.
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(Y9r x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(YcO9 input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res(Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
destruct(YkR x ws bs item Cx Placed)as(Base & Off).
assert(Older:forall a,w2n a+8<=w2n hp ->
(forall data cap,Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->(YcJ s ev)data(8*cap) ->
w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
memory t a=memory x a).
{ intros a Low Away.
refine(YXr input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim Low _ Run).
refine(YbPI s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size Small Heap.
apply(Away data cap Data Size Small Heap);right;exists l,cap;auto 8. }
assert(Band:forall a,w2n a+8<=w2n bs ->memory t a=memory x a).
{ intros a Low;pose proof Lay as(_ & _ & _ & _ & _ & _ & MF & FH & _).
apply Older;[lia|];intros data cap Data Size Small Heap _.
destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia. }
split;[|exact(YgkK x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(YclP x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;destruct I as[<-|[<-|[<-|[]]]].
* exact(YbD _ _(Ybw(strlit "journal_n")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
* exact(YbD _ _(Ybw(strlit "journal")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
* exact(YbD _ _(Ybw(strlit "journal_cap")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+ intros a[[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold Y5W,YhQ;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(YOw x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
unfold YA in Cell;apply Older;[lia|].
intros data cap _ _ _ _ Chain.
pose proof(SepRows r I data(8*cap)b len Chain Seg)as Away;unfold YS in Away;lia.
- split;[apply(YgX x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;auto|].
split.
+ pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yh4 x t hp top ws item C0(proj1 Span)_ Dom Byte _).
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
* intros base len a R W.
pose proof(Ykw x hp ws item Low C0 base len R)as(_ & _ & End).
unfold YA in W;destruct R as[(-> & ->)|Seg];[apply Band;lia|].
apply Older;[lia|];intros data cap _ _ _ _ Chain.
pose proof(SepCache data(8*cap)Chain base len Seg)as Away;unfold YS in Away;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End Qccv.

Module Qa3m.
Import QdM.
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
Import QjY QHw QayS QaE7 Qax4 QaA9 QeD Qb9 QGm Qiw Qas QY QT Qah Qce Qan QoU QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai QJ Qsv QQS Qccv Qaa QN Qaq QdY Qar Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem Yeor input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
Yjs s bs tx msg fence first ev ->
(forall q,List.In q items ->Yat(YcJ s ev)q) ->
(forall b len,YcJ s ev b len ->forall c k,YV item c k ->YS b len c k) ->
reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yclf s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "emit_transfer_log").
Proof.
intros D boot main builder Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.
assert(FromY:(@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items)z /\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ycb x y z bs tx
(YdM x x y bs tx eq_refl(Yja x bs tx))(proj2 FromY))). }
refine(YizV input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Res SepRows SepCache _
(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End Qa3m.

Module Qaa6.
Import Qab QclR QdM Qa7j Qk2 Qaq QaO Qar Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qamw QjB QPb QaGd QY QT QaQ9 QaqP QU Qax Qdl Qp7 Qbjx QaD QQ Qa6 Qdc QeV Qd7 Qaf Qao Qaq6 QJ Qblz Qag QN QdY Qaz QaZ4 Qby Qam QAy.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation Yxy := (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaE clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.


Lemma Y6F {F}(s t:state 64 F)bs tx:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->account_snapshot s t bs tx.
Proof.
intros Mem Dom Byte;split.
- intros spec I z h br R Name Keep;split.
+ unfold Yj;rewrite Mem;exact Name.
+ intros b len a Part Cell;rewrite Mem;exact(Keep b len a Part Cell).
- intros X Prev hp r(Base & Width & Wide & Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+ refine(Ylh t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl
(eq_sym Dom) (eq_sym Byte)_).
intros;now rewrite Mem.
+ unfold Yj in Slot;now rewrite Mem in Slot.
Qed.

Theorem YfEo {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
reached clear_storage en YHn caller ->
account_snapshot en caller bs tx.
Proof.
intros Map(Ready & Reads & Floor & Linked)Order Key High After At.
set(P:=fun s=>account_snapshot en s bs tx).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Snap.
exact(Ycb en s t bs tx Snap(Y6F s t bs tx(f_equal fst Data)Dom Byte)). }
assert(Seed:P en)by exact(Yja en bs tx).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YHn=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(YavQ clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YHn caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(Ydf _(@YbP F 10)p Good s t r
(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(@YbP F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcG s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YR3 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(Yeb s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en z tx(proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
refine(Ycb en z t bs tx(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YbAu z t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32)tab ret(proj1 Tz)ltac:(right;right;now left)Field
(path_mapped _ _ _ _ Map Entered)T _).
left;exists key,(n2w 1);exact(conj K(conj V Run)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcG s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en Yxy z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yxy
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjn z t(YE bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(YR3 en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
refine(Ycb en s t bs tx Live _).
exact(Ygfw s t bs pl rows n bo arr tx log builder msg fence first
(proj1 Order)ltac:(lia)Names Domain Byte Words(proj1 Init)).
Qed.
End Qaa6.

Module QbxA.
Import Qaa6.
Import QbHC Q81 QaR QaT Qae.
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
Import QaA QaWZ Qas QY QT QU Qp7 QZ QaD QQ Qab QJ QaqX Qa7j QdM QaJQ Qie Qbf QaG QN Qaq QG Qaz QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiuR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first rowfloor kbuf address lo L tab key ret:
mapped s ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address builder msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M(prior & (rn & N & _ & D & _ & R & _) & _)Before After Slot T K Run.
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YaDN(Yh guestFn_jdel)s s t hp log tab key rn ret M H Lim Fit J Cap T K N
(reached_root _ _)Run)as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Y6F s t bs tx(f_equal fst Same)Dom Byte). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:YZ en bs tx msg fence first owns).
{ refine(YU5 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 32=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ycb s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdM en fin t bs tx Ft _).
refine(YbAu en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 32 20 24 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
now right.
Qed.
End QbxA.

Module QbPL.
Import Qaa6 QbxA QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qamw QjB QbDk QbDl QbzP QbjS QbDm QPb QeD Q8u Qas QY QT QP5 QaQ9 QU QbwT Qp7 QaD QQ Qa6 Qab QJ Qac Qag Qaa QN QdY QG Qaz QaZ4 Qby QaO.
Import QJu.
Import Qnl Qnt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).



 
Theorem YfDY start u t ret L ws item kb:
mapped start ->reached QG.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
account_snapshot u t bs tx.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra & Ca);split.
- refine(Yx7 a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(Ya2G a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yatm u t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Y6F u t bs tx(f_equal fst Early)Domain Byte).
- assert(Pre:P caller).
{ refine(YdVl u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YdVj x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).
pose proof(YfEo u caller bs pl rows n bo arr tx log builder msg fence first
Map Init Order Key KeyGap After At)as Scan.
refine(YdM u last t bs tx Exit _).
refine(Ycb u z last bs tx(YdM u caller z bs tx Entry Scan)_).
pose proof Init as(Ready & Reads & Floor & Links).
destruct(YR3 u caller YHn(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(Yeb caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YVF u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
exact(YiuR z last bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L tab addr value
(path_mapped _ _ _ _ M Path)Rz Before After Slot T K Eval).
Qed.
End Loss.
End QbPL.

Module Qbsc.
Import QbHC Q81 QaR QaT Qae.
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
Import QaA QaWZ Qas QY QT QU Qp7 QZ QaD QQ Qab QJ QaqX Qa7j QdM QaJQ Qie Qbf QaG QN Qaq QG Qaz QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yfl5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YCk(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V
(reached_root _ _)Run)as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:YZ en bs tx msg fence first owns).
{ refine(YU5 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 16=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ycb s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdM en fin t bs tx Ft _).
refine(YbAu en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 16 20 24 32)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.
End Qbsc.

Module QbT8.
Import QDp Qaa6 Qbsc QdM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Q3j QjB Qa06 QhC QNS Qbdx QeD QCE Q8u QNR QY QT QCT Qa9A QU Qp7 QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QHK QN Qar QG Qaz Qby QaO Qad Qeu Qng QaT QAy.
Import QJu.
Import Qnl Qnt QbwV.
Open Scope N_scope.


Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yh6H(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->YbS u bs tx ->YbT u tx ->
(forall spec,List.In spec tx_rows ->YfH u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
account_snapshot u v bs tx /\Rows v /\Cache v) ->
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->(YcL bs ca \/YiV en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
account_snapshot en t bs tx /\Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>account_snapshot en st bs tx /\R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
(YcL bs ca \/YiV st bs tx msg fence first ca) /\Rows st /\Cache st).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Snap & Tables & Indexes & Ordered & Linked & Read & Ru & Cu);split.
{ exact(Ycb en u v bs tx Snap(Y6F u v bs tx(f_equal fst Data)Dom Byte)). }
split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(YqK u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuU u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Snap & Tables & Indexes & Ordered & Linked & Read & Ru & Cu).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YcGt start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split.
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG en u tx Code Visit Ts)as(tab & k & val & _ & Slot & T & Arg & V).
exact(Ycb en u v bs tx Snap
(Yfl5 u v bs pl rows n bo arr tx log builder msg fence first tab k val value
(path_mapped _ _ _ _ Map Visit)Tables Before After J C Slot T Arg V Eval)). }
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,Ya u(strlit "key")key ->
reached jset u(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx3 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YaDM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+ destruct(YaZe en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(YqK u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)as(Step & Layout).
split;[exact(Ycb en u v bs tx Snap Step)|].
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(YqK u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(YYz en t ret P Code Same Writers Run
(conj(Yja en bs tx)(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0))))))))as(Sn & _ & _ & _ & _ & _ & Result).
exact(conj Sn Result).
Qed.
End QbT8.

Module QaFJ.
Import Qau2 QbPL QbT8 QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qamw QjB QbDk QbDl QbzP QbjS QbDm QPb QeD Q8u Qas QY QT QP5 QaQ9 QU QbwT Qp7 QaD QQ Qa6 Qab QJ Qac Qag Qaa QN QdY QG Qaz QaZ4 Qby QaO.
Import QJu.
Import Qnl Qnt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).



Theorem YbcK start u t ret ca L ws item kb:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YuH log L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
Ya u(strlit "addr")ca ->(YcL bs ca \/YiV u bs tx msg fence first ca) ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
account_snapshot u t bs tx /\Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM & Index & Floor & All)Key Ru Cu Arg Read Run.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(Yh6H start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
split.
- exact(YfDY bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
- exact(Ycij bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.

End Loss.
End QaFJ.

Module QbAt.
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

Import QT Qah QaU Qba Qlj QTC Qs2 Qbk Qdj Qcs Qaf QJ Qaa QiO QN QG QhV.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Theorem YbKm input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_move_ether)sys ->
reached(Yh guestFn_move_ether)sys p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Safe).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe move_initialized Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _
(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3z input ctxt s0 k st D Visit).
Qed.
End QbAt.

Module QS4.
Import QZj QaFJ Qaa6 QTD QdM QaG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qi7 Qau2 QaNt QJu QawR QPl QvN QaAE QAs Qb9 QYe QaeT QbrH QNR QDP Qas QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD Qhk QQ QbZ Qa6 QeV Qsk Qn5 Qab Qai Qd7 Qaf QJ Qcn Qsv Q0T QbAt Qnu Qaa QN QdY QG Qnt QbpX Qaz Qby Qad Qam QAy QaJe Q1m.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem Yffh input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Yba start ws ->YuH log L item ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiV en bs tx msg fence first sender) ->
(YcL bs recipient \/YiV en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Step fin /\account_snapshot en fin bs tx.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x /\account_snapshot en x bs tx) /\ R x /\ Yb1 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
refine(proj1(_:P fin)).
apply(Yd2B en fin P value M(conj(conj Initial(Yja en bs tx))(conj Live(fun X V=>V))));[| | | | |exact Whole].
- intros x y Same Domain Byte((Old & Snap) & Tables & Word);split.
{ split;[|exact(Ycb en x y bs tx Snap(Y6F x y bs tx(f_equal fst Same)Domain Byte))].
apply(YafG bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ intros X V;exact(proj1(proj2(YuU x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Old & Snap) & (Tables & Idx & Floor & Links) & Word)Frame Upper Keys;split.
{ destruct Old as(Rows & Place & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ycb en x y bs tx Snap
(Yaf9 x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yo in Ptr,Hh;rewrite Ptr in Hh;injection Hh as <-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)
Sponge(proj1 Work)Before After Rows Cache)as(Ry & Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_ & _ & _ & h & _ & _ & _ & (H & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ intros X V;exact(proj1(Yxg x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old & Snap) & Tables & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/YiV z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YqK en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YqK en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\Yb1 z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ intros X V;exact(proj1(Yaf3 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(Ya8u input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Rel & _).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows & Cache).
pose proof Tz as(Rm & Ix & _).
assert(Mode:account_key_phase true z tx key /\YeJ z bs key \/
YeR z tx 8 20 key /\YeR z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:YdQ z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QaeT.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(YfL z bs tx key Ix Look).
- right;exact(Yath z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ycb en z y bs tx(YdM en x z bs tx eq_refl Snap)
(Y7O input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(Yax9 input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb
D(fun p u=>YbKm input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy & Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old & Snap) & Ready & Word)Run.
pose proof(Ym2 en u move(Yh guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key /\(YcL bs key \/YiV u bs tx msg fence first key)).
{ destruct(YND en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YqK en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YqK en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key & A & Read).
pose proof Old as(Rows & Placed & Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Yol tx key \/YiV u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm & Ix & Floors & Links).
destruct(YbaC u last bs pl rows n bo arr tx log builder msg fence first rv key
(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)
as(Post & Idx & Order2 & Links2 & Pass & _ & Early).
split.
{ destruct(YkR u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(YbcK bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit & Rend & Cend).
split;[|exact(Ycb en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(YgX u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))).
Qed.

Theorem Yhjx input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Yba start ws ->YuH log L item ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiV en bs tx msg fence first sender) ->
(YcL bs recipient \/YiV en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Step fin.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
exact(proj1(Yffh input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient D Root Work Gap High Initial Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap)).
Qed.
End QS4.

Module Qa9Z.
Import QdM.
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
Import QJn QjY QJu QE0 QTC QS3 QeD Qb9 Qiw Qht QeH Qas QT Qah QU Qau Qan QaK QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qab Qai Qc8 Qaf Qs2 QJ Qcn Qag Qsv QQS QS4 Qaa QN QdY Qa3 QG Qaz Qby.
Import QNS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YjJM input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let Step:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->
Yba start ws ->YuH log items item ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->Step t /\account_snapshot en t bs tx.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(Yffh input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YMD _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem YfPC input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let Step:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
Yba boot ws ->YuH log items item ->
reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yclf s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "move_ether").
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YasQ input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(FromY:Step z /\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ycb x y z bs tx
(YdM x x y bs tx eq_refl(Yja x bs tx))(proj2 FromY))). }
exact(YjJM input ctxt initial k s ws item items address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End Qa9Z.

Module Qy1.
Import QxE QdM.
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
Import QjY QcH QJu QeD QGm Qas Qcj QeJ QoU QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ Qcn Qa9Y Qa3m Qsv Qa9Z QQS QeX QN Qaq QdY Qar QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yeoq input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
Ybf s ev msg ->Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
Yba start ws ->
(forall c k,YV item c k ->YS log YH c k) ->
(forall q,List.In q inner ->Yat(fun b len=>YcJ s ev b len \/YnD ws item b len)q) ->
(forall b len,YcJ s ev b len ->forall c k,YV item c k ->YS b len c k) ->
YbRM s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Yz s lower.
Proof.
intros builder D start U P Site Fetch Run Time(Floor & Order & Handles)Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
assert(Gap:YuH log inner item).
{ intros b0 len c size[(-> & ->)|(q & I & Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
assert(SepRows:forall q,List.In q inner ->Yat(YcJ s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YfPA s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner
input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YfPC input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(Yeor input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YfPB input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.

Theorem YitY input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
Ybf s ev msg ->Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
Yba start ws ->
(forall c k,YV item c k ->YS log YH c k) ->
(forall q,List.In q inner ->Yat(fun b len=>YcJ s ev b len \/YnD ws item b len)q) ->
(forall b len,YcJ s ev b len ->forall c k,YV item c k ->YS b len c k) ->
YbRM s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Yz s lower.
Proof.
exact(Yeoq input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)).
Qed.
End Qy1.

Module QaIX.
Import QxE QdM.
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
Import Qkh QcH Q4W QeD QGm Qas Qcj QlJ Qfq QeJ Qp7 QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK Qsv Qbcu QcwE QqV Qmz QGU Qi0 QB7 Qiv QeX QN Qaq Qar QG Qad.
Import Qy1 Qp1 QjB QoU.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YdrX input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
Ybf s ev msg ->Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->YtQ s ->
YrE s msg ->Yrv s bs tx msg fence first ->
YeG s t bs tx msg fence first ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
rj_inv s ev rec tail l bs tx msg fence first t /\
Yfm bs pl rows n bo arr tx log buf msg fence first t frames /\YqD s t.
Proof.
intros D start builder frames U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order Stack Owner Move Head.
destruct(YcOl input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order)as(H & R).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)
as(_ & ws & old & _ & Work & _ & _ & _ & Cache & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
split;[exact R|].
refine(YitJ s t ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb
Chain Nest X Ptr Stack Owner Order Move H R _ _).
- refine(YKY s bs pl rows n bo arr tx log buf msg fence first frames ws old kb Head _ C ltac:(lia)Cache).
destruct Owner as(owns & Rt & Full).
exists owns;split;[exact Rt|].
intros p r I b len Item;exact(conj(Full ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros item address inner Place Rows Sep High.
assert(Writers:YbRM s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Yz s lower).
{ refine(YitY input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Work _ _ _).
- exact(proj1(proj2 Head)ws item(proj1(proj2 Place))).
- intros q I d size b len[A|A]Seg.
+ apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact A]|exact Seg].
+ exact(Sep q I d size b len(or_intror A)Seg).
- intros b len A;apply(High b len);exists ev,rec;split;[now left|exact A]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After
Yz s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(Ycz s ev rec(proj1 X))
ltac:(rewrite Run;exact Time) (conj Rows Place)Writers Run)as((Nxt & Post) & _).
exact(conj Post Nxt).
Qed.
End QaIX.

Module QbuN.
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
Import QatA Qcc QaE Qj9 QuX QbS QqM Qkv Qt3 Qac QaX6 QqV Qje Qi0 QB7 Qiv QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 

 
Theorem YggP(start s t y:S)lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb:
Yl y=Yl t ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC s ev rec tail ->YtQ s ->
(qbb s ev rec t \/YS7 start s s t ev rec tail lower) ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YD t ev ->~YGE t) ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s((ev,rec)::tail)) ->
Yhu bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros End Chain Nest Pack Order Route Cells Fresh Bundle.
pose proof(proj2(YdC7 start s t lower ev rec tail root stack _
Chain Nest Pack Order(YbDS s ev rec tail Chain)Route Cells Fresh))as Back.
intros e r rest(E & R & Ch).
assert(Ct:YaK t e r rest).
{ rewrite(f_equal(@globals 64 _)End:globals y=globals t)in E,R.
exact(conj E(conj R(Yim y t e r _(eq_sym(f_equal(@memory 64 _)End))Ch))). }
apply(YiB bs pl rows n bo arr tx log buf msg fence first t y _ End).
exact(Ydbs t bs pl rows n bo arr tx log buf msg fence first _ ws kb _ Bundle(Back e r rest Ct)).
Qed.
End QbuN.

Module QaEk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj Qho Qb9 QdA Qas QlJ QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ Qaj Qj9 QuX QbE Qa5 QQ QbS QiT Qab Qkv QaH QcO QJ Qac QgK Qamy QaOK Qa3k QbuN QV4 QqV Qmz Qbl0 Qa7g Qa7h Qje Qi0 QB7 Qiv QeX QN QG Qay Qaw.
Import Ql0 Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yb2k(a u:S)bs pl rows n bo arr tx log buf msg fence first:=
exists ws kb X,YiP a bs pl rows n bo arr tx log buf msg fence first ws kb X /\
forall tag,Yds tag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds tag u bs pl rows n bo arr tx log buf msg fence first ws kb X.

Theorem Yjqe input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live Aux:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YcuH start head lower ->Yc0V start head lower bs tx msg fence first Live ->
Yc0U start head lower bs tx msg fence first Live Aux ->
YcuD start head lower bs tx msg fence first Live Aux ->
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->Live x ->Aux x ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a op ->List.In(w2n op)Yfi ->List.In(w2n op)Ynv ->Y7 a ->
w2n bs<=w2n log ->
(forall root stack ev rec tail l ws kb,
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yab x ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
(qbb a ev rec u \/YS7 start a a u ev rec tail lower) ->
YXR a u ev rec tail ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
forall stamp,Yds stamp a bs pl rows n bo arr tx log buf msg fence first ws kb(YnT a((ev,rec)::tail)) ->
Yds stamp u bs pl rows n bo arr tx log buf msg fence first ws kb(YnT a((ev,rec)::tail))) ->
Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y /\
Yb2k a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Launch Quiet Paid Create x y j Past On Run Next Time Lx Evidence Bank W
(Full & Floor & Own & Order & Store)pc u op a Pc Site Fetch Call NC EndFull No I Byte Arena Before Action.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(proj1(Yir start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(Yhz x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill))).
assert(Chain:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(Ya1 x a bs tx msg fence first eq_refl owns Rt)Ch). }
assert(Handlers:Y5O(w2n op)Yz a a ev rec tail).
{
destruct((N.eqb(w2n op)244 || N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
Arena ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241 || N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[Ynv List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YdJ7(w2n op)Yz a a u ev rec tail l bs tx msg fence first
Ca Xa(Yz0 x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites & Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
Arena ev rec tail root stack C Exec Nest Buf)as(By & Route).
pose proof(YdNW start a u ev rec tail lower
(YP _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
destruct(Yj5 input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hb).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)
as(_ & ws & old & _ & _ & _ & _ & _ & Cache & _).
assert(End:Yl y=Yl u)by(rewrite EndFull;reflexivity).
enough(Init:YiP a bs pl rows n bo arr tx log buf msg fence first ws kb(YnT a((ev,rec)::tail))).
{ destruct(YbL4 bs pl rows n bo arr tx log buf msg fence first ws kb(YnT a((ev,rec)::tail))
a u Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key))as(Post & Motion).
refine(conj _(conj(Ya2I x a u y eq_refl End Motion)_)).
2:{ exists ws,kb,(YnT a((ev,rec)::tail)).
exact(conj Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key)). }
exact(YggP start a u y lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb
End Ca Nest(proj1(proj2 Xa)) (YD6 x a eq_refl Order)Route Cells Fresh Post). }
refine(YKY a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain Before Cache).
destruct(Yz0 x a bs tx msg fence first eq_refl Own)as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(YxI x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
Qed.
End QaEk.

Module Qbl4.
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

Import Qc2F Q8v QayA Qci Qxq QT QeJ QaK Qbu Qgx Qbr QaM QbZ QbS Qbp QaCq Qai QJ Qac Qag QadX Qbbe QxF QjA Qaa QN Qaq QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Yj33 input ctxt s0 k lower(a u:S)op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Y7 a ->
(forall e pre,reached Yz a(Yh(Yaz op))e ->Yl e=Yl a ->
evaluate(before_mark YbU(Yh(Yaz op)),e)=(None,pre) ->Yh3 pre ev) ->
(forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
QaCq.paid_ready h(Yaz op)) ->
(forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre rr,evaluate(before_mark YbU(Yh(Yaz op)),h)=(rr,pre) ->YaU rr ->
YMA a pre ev) ->
(forall h y r,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
evaluate((Yh(Yaz op)),h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yef a p b len ->
forall x,YA b len x ->memory y x=memory a x) ->
Yc3s op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp & fp & sp & (Hp & _) & _ & Hi & _)Room Ready Prefix Heap h y r At Eq Eval Flow.
assert(Kind:Yaz op=guestFn_op_callcode \/Yaz op=guestFn_op_call)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Eval)as Le.
assert(Rows:forall target v en,caller_path YbU target v(Yh(Yaz op))h ->
reached(Yh(Yaz op))h Ybm en ->Yx en=Yx v ->
YDt v en ->Yzd en).
{ intros target v en Path Hit Same Addr.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
exact(Y1b _ _ h pre v en Exec Hit Data(eq_trans Same(eq_sym Data))Addr
(Ready h At Eq pre v target Exec Path Data)). }
destruct(Yf17 input ctxt s0 k lower a h y(Yaz op)r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(Yn _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) (proj1(or_comm _ _)Kind)Nest X Hp Hi
(fun pre rr E L=>YdOq a pre ev(Prefix h At Eq pre rr E L))
Rows(fun pre E=>Room h pre At Eq E)Eval Flow)
as((Place & _) & Frozen & _).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Qbl4.

Module Qbl5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QeD QbTz QR9 Qxq Qcj QT Qkb Qb8 QaK Qap QaE Qgx QbQ QTs QFp Qte QpV QQ Qab Q5G Qccb QaB4 Qc6v Qbr4 QaeA QbHr Q3P Qai QJ Qac Qag QxF Qaa QaG QN QG Qet Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YkyP input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
evaluate(Yey op,e)=(None,pre) ->Yh3 pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(Yei a e ev rec Data Ex)as Se.
pose proof(Yej a e ev Data Pb)as Be.
assert(Ae:Y7 e)by(unfold Y7,YaL in *;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:rjbL e ev rec e)by exact(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)).
pose proof(evaluate_decls_functions _ guestAst s0 D)as Cs.
pose proof(Yn _ _ _ _ _ _ Site Rl)as Root.
assert(Kind:exists bnd,(Yaz op=guestFn_op_call /\bnd=YRE) \/ (Yaz op=guestFn_op_callcode /\bnd=cc_bnd)).
{ destruct Op as[->| ->];[exists YRE;left|exists cc_bnd;right];split;reflexivity. }
destruct Kind as(bnd & Kind).
refine(proj2(YePv e pre ev rec _ bnd Kind Me Fr Gap _ Ie Exec)).
intros site f args B Wm Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix & Fits)Enter Run Fl.
destruct(YgN YbU _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YEE start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap Ix Enter Run Fl)|].
exact(YbrK start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Run Fl Fits). }
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yfh8 input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YdPH input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(YKb op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|Al]].
- exact(YePq input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst f;destruct Op as[->| ->].
+ exact(Ygzm input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
+ destruct Kind as[(Bad & _)|(_ & ->)];[discriminate Bad|discriminate B].
Qed.
End Qbl5.

Module Qaji.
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
Import Qi7 Qbe QaVr QbYG QaKi QK8 QPW QT QU Qan Qaj Qhk QQ Qab Qai QJ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YdP2 sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ykz en z bs tx msg fence first sel.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof(proj2(YdC6 sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(Y1E en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YhT en y last _ _ _ _ _ sel(YhT en x y _ _ _ _ _ sel(YnN en x _ _ _ _ _ sel eq_refl)Keep) (Yad3 y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qaji.

Module Qaic.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QyJ QbeR QaE4 QK8 QeD QR9 Qxq Qcj QY QT QU Qm7 Qb8 Qan QaK Qap QaE Qgx QbQ Qhk QaV Qte QsK QKZ QQ Qab Q5G QaeA Q3P Qai Qao QJ Qac QaUJ QaKP Qnu Qaa QaG QN QG Qam Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ycx8 sel input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YF<=w2n bs ->YdG x bs pl rows n bo arr tx log builder msg fence first ->
(Yabm x bs tx key \/ YdQ x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->
Ykz x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
refine(YhT x en z _ _ _ _ _ sel(YnN x en _ _ _ _ _ sel eq_refl)_).
destruct Query as[Query|K].
2:{ destruct(YfL en bs tx key(proj2(proj2 Ien))
(YCQ x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx & Bl).
exact(YaWC sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz(proj1 Ien)Floor key Tx Bl Arg). }
assert(Q:Yabm en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(Ynf x en _ _ _ _ eq_refl Tx)(Ynf x en _ _ _ _ eq_refl Bl)). }
exact(YaoD sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yhw(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma Yk6S sel input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YF<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm /\ YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
Ykz x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(YaRB op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(Ycx8 sel input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix
(or_introl(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.

Lemma Yj4A sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
sender_site site=true ->YJ site(strlit "get_account")args ->
forall x p ls rt r z,reached(Yey op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ykz x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(YrB a u e x z YbU _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(Yk6S sel input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKb op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a x addr Reg Key)).
Qed.
End Qaic.

Module QcMm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QK8 QR9 Qxq Qcj QT Qpd QU QSQ Qb8 QaK Qap QCX Qgx QaV Qte QsK QQ Qab QbTV Q2s Qai Qao QJ Qac Qag Qaic Qaa QN QG Qam QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yj3R sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
YJ site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(Yey op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->
Ykz v fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YrB a u e v fin YbU _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:YanZ site=true).
{ unfold YanZ;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(YbZS _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.

assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Yaai input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)
as(key & _ & _ & Ien & Addr & Target).
set(en:=set_locals ls(dec_clock x))in *.
refine(Ycx8 sel input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End QcMm.

Module QcwF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QyJ QK8 QeD QR9 Qxq Qcj QT Qpd Qkb Qm7 QSQ Qb8 QaK QZ Qap QbV QCX Qgx QbQ QaV QvG Qte QpV QsK QQ QbZ QjR Qab Qaez Q5G Qai Qaf Qao QJ Qac Qag Qaji QcMm Qaic Qaa QaG QN QG Qam QS2 Qjh Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yj2i sel input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(Yey 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Ykz x fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(YrB a u e x fin YbU _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yaxe input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVs
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(YalZ _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfh z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YVW 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
exact(YhT x inner fin _ _ _ _ _ sel(YnN x inner _ _ _ _ _ sel eq_refl)
(YdP2 sel input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma Yj19 sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->
YJ site f args ->
forall x p ls rt r z,reached(Yey op)e site x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ykz x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YUB f W Ne Nw);contradiction.
- intros x p ls rt r z At En Run Fl.
destruct(sender_site site)eqn:Yes.
+ exact(Yj4A sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+ exact(Yj3R sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(Yj2i sel input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcwF.

Module QcwG.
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

Import QyJ QK8 Qxq Qcj QT Qpd Qkb QSQ Qb8 QaK Qap QbV QCX Qbu Qgx QaV Qte QpV QQ QbZ QjR Q2s Qai Qao QJ Qac Qag Qcwo Qaa QN QG QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yj3p sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
forall x p ls rt r z,reached(before_mark YbU(Yh f0))e site x ->rjbL x ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Ykz x z bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0.
refine(YgMH sel input ctxt s0 k lower a u e x0 ev rec YbU _ site f args bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0).
intros x p ls rt At Enter.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yaai input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcwG.

Module QcwH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa25 QyJ Qa5z Qb4b QK8 Qalb QUK QanJ Qcj QT Qpd QXl QSQ Qb8 QaK Qap QCX Qgx QaV QsK QQ QEI Qamd Qab Qb4z Qan0 Qao QJ Qac QbiA Qaa QaG QN Qy8 Qam QS2 Qact Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem Yj4Y sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(YaY s(n2w op)) ->
YG ev ->Yaw s ev rec ->Y7 s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrM(Yey op)e P ->
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Ykz x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YaZ7 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YaVF op Op)as(Cut & Only & Scan & _).
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:YrM(YJN op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Ycva op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(YcuS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y60 _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:YEg(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Ygx op)site)eqn:Mk.
- apply YbaV in Mk;subst site;destruct Here as(_ & <-).
apply(Y4r x ev ls Fe(proj1 Px));exact(Y4K x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YaHw op e x site args Op M At Here Mk)as(-> & ->).
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e x delegated_warm(proj1 M)At eq_refl)as(mid & Price & Tail).
destruct(Yaxf op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm & _) & _).
destruct(YdNn(paid_tail op)_ e mid x(Ygx op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(Yaa7 op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(Y4K x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }

destruct Word as(addr & Addr & Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in *.
exact(YhT x en t _ _ _ _ _ sel(YnN x en _ _ _ _ _ sel eq_refl)
(YcVT sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx
(Ynw x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y0x(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcwH.

Module Qbsd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Q7M QDj QyJ QaDU QblO QaKi QaeS QK8 QeD QPW QWK Qxq Qcj QT Qkb Qax Qb8 QaK Qap QbV QCX Qgx QbQ QhE Qbr Qte QpV QQ QjR Qab Q5G Qadc Qai Qao QJ Qac Qag QcwF QcwG QcwH QaW9 Qbj3 Qaa QaG QN QG Qet QS2 Qjh Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ycu5 sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
forall pre r,evaluate(Yey op,e)=(r,pre) ->YaU r ->
Ykz a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>Ykz a y bs tx msg fence first sel).
assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 e).
{ unfold Y7,YaL in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qkh.YeG a y ev ev ev ev ev).
{ intros y owns(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(YjR a ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
set(q:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa7.Ydg in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(YhT a x z _ _ _ _ _ sel Lx
(Yad3 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YcnO a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_ & Watch) & Lx) & B & A)Enter Eval Good.
assert(Keep:YahI a ev rec q z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgN YbU _ _ _ _ _ _ _ _ SiteE At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YaG5 start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(YhT a x z _ _ _ _ _ sel Lx(Ya5K sel start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- assert(Wm:Ydv YhZ name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+ destruct(YdKZ x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz & _) & Bz & Az) & Slot).
destruct(YjR z ev rec 112 Fr Gap Sz eq_refl)as(_ & _ & _ & _ & _ & Apart & _).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+ refine(YhT a x z _ _ _ _ _ sel Lx _).
destruct(classic(name=strlit "warm_address"))as[->|Nw].
* destruct Lay as(_ & _ & Ix0 & Handles).
refine(Yj4Y sel a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me Fe Fr Ex Arena RM Links W1 W2 _ Cb site x args p ls rt At Here Enter out z Eval Good).
exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix0)Links W1 W2)
(conj Ix0 Handles))).
* destruct Wm as[Wr|Other].
-- exact(Yj3p sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wr Ne Nw Here x p ls rt out z At Ix Enter Eval Good).
-- refine(Yj19 sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args(or_intror Other)Ne Nw _ _ Here x p ls rt out z At Enter Eval Good);
destruct Other as[->|[_ ->]];intro Bad;discriminate Bad. }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(YnN a e _ _ _ _ _ sel Eq))
(conj(Yej a e ev MG Pb)Ah)).
Qed.
End Qbsd.

Module QbuO.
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
Import QyJ Q8v QayA QeD Qxq Qcj QY QT Qb8 QaK Qap Qgx QbQ QaV Qte QpV QaM QQ Qbp QaCq Qai QJ Qac Qag Qbsd QbeZ QaW9 QaCR QeX QjA QaG QN Qaq QG Qjh Qaw Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yj3x input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
paid_ready e(Yaz op) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yh(Yaz op))e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->Yzd en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(Yey op,e)=(None,pre) ->
caller_path YbU tgt v(Yh(Yaz op))e ->
Yx pre=Yx v ->Yx en=Yx v ->YDt v en ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yef a ptr b len ->
forall q,YA b len q ->memory mid q=memory en q) ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yef a ptr b len ->
forall q,YA b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(owns & R & Chain)Ready Run Flow Success ptr z InP b len Seg q InQ.
destruct(Chain ptr z InP b len Seg)as(Own & Floor).
pose proof R as(hp & _ & _ & _ & Hp & _ & Lim & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo & Hi).
assert(Loc:YPq ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);change(w2n Yy)with scratchStart in Lim;lia. }
assert(Mem:memory e=memory a)by exact(f_equal(@memory _ _)Fe).
enough(Keep:Yj t q 0=Yj e q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),Mem in Keep;exact Keep. }
refine(proj1(YePz q 0 e t ev rec op r Op Me Fr Gap Loc _ Ready Run Flow _)).
- intros pre rr Pre Good.
split;[exact(proj1(Ya7a input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0),Mem.
exact(proj2(Ycu5(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre rr Pre Good owns R)
b len q Own Logic.I Floor InQ).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Success en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ).
Qed.
End QbuO.

Module QdG0.
Import Qbg Qab QbZ.
Import QaE Qj3 Qa5M QR1 Qaw8 QdY QaWi QbuO Qaa QaW Qag QK8 Qao.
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
Import QyJ Q8v QayA QeD Qxq Qcj QY QT Qb8 QaK Qap Qgx QbQ QaV Qte QpV QaM QQ Qbp QaCq Qai QJ Qac Qag Qbsd QbeZ QaW9 QaCR QeX QjA QaG QN Qaq QG Qjh Qaw Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yj3w input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
sourceBase<=w2n bs ->
(forall pre v tgt,evaluate(Yey op,e)=(None,pre) ->
caller_path YbU tgt v(Yh(Yaz op))e ->Yx pre=Yx v ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YaQJ e pre ev bs tx msg fence first) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yef a ptr b len ->
forall q,YA b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Base Carry Run Flow.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YD e ev)by(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
refine(Yj3x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain _ Run Flow _).
- intros pre v tgt Pre Path Data.
destruct(Carry pre v tgt Pre Path Data)as(Tables & Journal & Key).
exact(YWw e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ.
destruct(Carry pre v tgt Pre Path E1)as(Tables & Journal & Key).
pose proof(YYh e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(Yn _ _ _ _ _ _ Rl Hit)as At.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Call))as Time.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))
Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P Time Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp & _ & Bp & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
destruct Chain as(owns & R & Ch).
destruct(Ch ptr z InP b len Seg)as(Own & Floor).
pose proof(proj1(Ycu5(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
rewrite(f_equal fst Same:memory en=memory pre).
refine(proj2(YeEl pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>True)input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Dt Bt owns Rp)b len q Own Logic.I Floor InQ).
unfold Ybm;rewrite Call;exact Time.
Qed.
End QdG0.

Module Qbl6.
Import QdG0 QUe Qxi Qkg Qan.
Import Qbg Qab QbZ.
Import QaE Qj3 Qa5M QR1 Qaw8 QdY QaWi QbuO Qaa QaW Qag QK8 Qao.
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
Import QyJ Q8v QayA QeD Qxq Qcj QY QT Qb8 QaK Qap Qgx QbQ QaV Qte QpV QaM QQ Qbp QaCq Qai QJ Qac Qag Qbsd QbeZ QaW9 QaCR QeX QjA QaG QN Qaq QG Qjh Qaw Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yj3v input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yef a ptr b len ->
forall q,YA b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run Flow.
assert(Base:sourceBase<=w2n YF)by(vm_compute;discriminate).
refine(Yj3w input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain(N.le_trans _ _ _ Base(proj1 Lay))_ Run Flow).
intros pre v tgt Prefix Path Data.
refine(YaxO input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix _).
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & L).
unfold Yey in Prefix;rewrite Prefix in RunW;injection RunW as <-.
lia.
Qed.
End Qbl6.

Module QclU.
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
Import QyJ Qaw8 QeD Qkg Qcj QY QT Qb8 QeJ QaK QaWi QaE Qgx QbQ Qaj Qbr Qte QQ QbZ QbS Qbp Qab QaCq Qai QJ Qac Qamy Qbl4 Qbl5 Qbl6 QbeZ QaW9 Qxi QadX Qbbe QUe QeX Qaa QaG QN QdY QG Qjh Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yj3n input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre rr,evaluate(Yey op,h)=(rr,pre) ->YaU rr ->YMA a pre ev) ->
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Cells.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached Yz a(Yh(Yaz op))e ->
Yl e=Yl a ->QaCq.paid_ready e(Yaz op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YD e ev)by(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(YaxO input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exact(YWw e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
assert(All:Yc3s op a ev rec tail).
{ refine(Yj33 input ctxt s0 k lower a u op ev rec root stack tail l D U P Site Body Low Op Nest X Arena _ Ready Cells _).
- intros e pre Rl Fe Prefix.
exact(YkyP input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix).
- intros e y r Rl Fe Run Flow.
refine(Yj3v input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail y r
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run _).
destruct Flow as[(v0 & ->)|(err & ->)];[exact Logic.I|reflexivity]. }
split.
- intros h y r At Eq Run;exact(All h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Stack:Yaw y ev rec).
{ pose proof(path_mapped _ _ _ _ M At)as Mh.
refine(proj2(Yj3T h y ev rec op _ Op Mh Fr Gap _(Ready h At Eq)Run eq_refl _)exn eq_refl).
- intros pre rr Pre Flow.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory a)).
rewrite Slot.
exact(Ya7a input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site At Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Flow).
- intros en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(Yn _ _ _ _ _ _ At Inner)as Hit.
destruct(YcnY input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Hit)(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_intror Rows)U P
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body ReturnG))ReturnG)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & _ & Parent & _).
exact Parent. }
destruct Stack as((V & C & E & _) & _).
exact(conj V(conj C(conj E(All h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QclU.

Module QaX8.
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
Import Qa8H Qbe QT QU Qm7 QaK Qap Qap0 Qbu Qaj QaV QbuB Qj9 Qsb QpV QsK QQ QbZ Qab QXQ Qai Qao QJ Qaa QUA QaG QN Qatj QkW QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition Y4O root(e o:S)ev rec site f args:=
forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjbL o ev rec z /\forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Theorem Yfo7 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YPP en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(YbHt x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YaXu input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
exact High.
Qed.
Lemma YhAc input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
Y4O(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yd9U input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yfo7 input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(YoF o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yhw(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.

Lemma Yc36 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y4d(set_locals ls(dec_clock x))) ->
Y4O(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Ya7U input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YHS input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yhw(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QaX8.

Module Q9Z.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QyJ QeD QR9 Qxq Qcj QT Qpd Qkb QSQ Qb8 QaK QZ Qap QbV QCX Qbu QaE Qgx QbQ QZh QvG Qte QsK QQ QbZ QjR Qaez Q5G Q2s QaB4 Qbr4 QaeA Q3P Qai Qaf Qao QJ Qac Qag QaX8 QbZa Qb4H Qaa QaG QN QG QS2 Qjh Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yj2j(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
Y4O(before_mark YbU(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YhAc input ctxt s0 k lower a u e o ev rec YbU _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yaxe input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVs
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(YalZ _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfh z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YVW 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.

Lemma Yj3q(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
Y4O(before_mark YbU(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
refine(YgML input ctxt s0 k lower a u e o ev rec YbU _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Ya66 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.

Lemma YagZ(o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
Y4O(Yey op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(Yey op)e site x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Ybia input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter). }
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(YalJ input ctxt s0 k lower a u e o ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here Seeds
x p ls rt r z At Ix Enter Run Fl).
- exact(YcFh _ e o ev rec site args Me Fr Gap Here Seeds
x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yc36 input ctxt s0 k lower a u e o ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(YKb op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(Yj3q o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(Yj2j o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Q9Z.

Module Qccw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Q7M QyJ QaDU QeD Qxq Qcj QY QT Qkb Qax Qb8 QaK QZ Qap QbV Qgx QbQ QhE Qbr Qte QpV QQ QjR Qab Qadc Qai Qao QJ Qac Qag Q9Z QadX Qbj3 Qaa QaG QN QG Qet Qjh Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YePH input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
forall pre r,evaluate(Yey op,e)=(r,pre) ->YaU r ->
YMA a pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).

assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 e).
{ unfold Y7,YaL in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qkh.YeG a y ev ev ev ev ev).
{ intros y owns(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(proj2(proj1(proj1(YcnO a ev ev ev ev ev ev rec q Fr Gap Cls Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre _ r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_ & Watch) & _) & B & A)Enter Eval Good.
assert(Keep:YahI a ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgN YbU _ _ _ _ _ _ _ _ SiteE At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
exact(YaG5 start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good).
- assert(Wm:Ydv YhZ name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
destruct(YagZ x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
x p ls rt out z At Ix Enter Eval Good)as(((Sz & _) & Bz & Az) & K).
destruct Watch as(_ & Bank & Slot).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(K q(proj1(proj2(proj2 Cls))))Slot)]].
assert(Same:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply K.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(Bank base cap E F). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))Logic.I)
(conj(Yej a e ev MG Pb)Ah)).
Qed.
End Qccw.

Module Qbse.
Import Qbl0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QvZ Qho QeD QdA QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ Qaj QbE Qa5 QQ QaQ QbS QiT Qab QlB Qai QaH QcO QJ Qac Qamy Qlc Qgd QclU Qccw Qot QuO QkL Qlr QeX Qaa QaR QN Qk8 QG Qay Qet QpW Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YeQ9 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->YAs start lower ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns /\YiM head msg owns) ->
Yc0U start head lower bs tx msg fence first Live(fun x=>Ym4 bs tx msg fence first x /\Yob head bs msg x).
Proof.
intros D start U P At Paid RootAt Heap x y j Past On Run Next Cut Lx(Keys & Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(Yej x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail C Keys Saved).
- refine(YtR head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YtT head bs msg x ev rec tail Targets C Missing). }
pose proof(YfS bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(Yqp bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
refine(Yj3n input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U P Site Body Low Lop Nest X Arena Lay Links W1 W2 Pb Tables Targ Chain Jname _ _).
- intros h AtH En pre Prefix Time.
pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2
(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Pb Arena h pre AtH En Prefix Time))).
- intros h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(YePH input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Hit))Eq Fr Gap Ex Arena Lay Links W1 W2 Pb Tables Targ).
Qed.
End Qbse.

Module Qur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qmp Qkm QtF Qas Qbj QbE Qa5 QaQ Qai QJ Qac Qa3k QjU Qlc QvQ Qbl0 Qa7g Qbse Qa7h QuO QkL Qlr QaR QN Qk8 QG Qwz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YXS(start:S)lower:=
forall head bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop),
let Active:=fun x=>Live x /\YgT start head bs pl rows n bo arr tx log buf msg fence first Live x in
let Aux:=fun x=>Ym4 bs tx msg fence first x /\Yob head bs msg x in
reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns /\YiM head msg owns) ->
YAs start lower /\YzN start lower /\Ymi start lower /\
YcuH start head lower /\Yc0V start head lower bs tx msg fence first Active /\
Yc0U start head lower bs tx msg fence first Active Aux /\
YcuD start head lower bs tx msg fence first Active Aux.

Lemma YcVQ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YAs start lower ->YzN start lower ->
YbME start lower ->YbCG start lower /\QvQ.payment_rejected start lower ->
YXS start lower.
Proof.
intros D start U P Warm Paid Cr Launch Dispatch head bs pl rows n bo arr tx log buf msg fence first Live Active Aux At Source.
assert(RootAt:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Active x ->
forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ intros x Past _ _(H & Head);exact(proj2(proj2(proj2 Head))Past H). }
pose proof(fun x(H:Active x)=>Source x(proj1 H))as Heap.
refine(conj Paid(conj Cr(conj Warm _))).
refine(conj(YgyL input ctxt s0 k head lower D U P At Launch Dispatch)(conj _(conj _ _))).
- refine(YeRc input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P _).
intros x Past On Time H;pose proof(proj2(proj2(proj2(proj2(RootAt x Past On Time H(dec_clock x)eq_refl)))))as J.
exact(conj(proj1 J)(proj1(proj2 J))).
- exact(YeQ9 input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Paid RootAt Heap).
- exact(YeQO input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Warm Cr RootAt Heap).
Qed.
End Qur.

Module QdG1.
Import Qv1 QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QXH QaeS QaEf Qbcd Qa4m QT Qfq Qb8 QaK Qap QaE QCD QWz QaD QbK QaV Q4k Qbr QpV QaM QQ QbZ QjR Qab Qai QcO QoB QJ Qac Qag Qof Qiv QkZ Qaa QN QG Qj3 Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmE input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot s x bs tx in
(forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->Yrj pre t ev ->
Layout t /\Yce t).
{ intros pre((Ex & _) & _) (L & Snap)Tail.
destruct(YjR pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:Ykc pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[split|exists ev,rec;auto].
+ exact(Yb8t cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L).
+ exact(Ycb s pre t bs tx Snap
(YeRw cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path)). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP L(ex_intro _ _ eq_refl) (One eq_refl))as(Pin & Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(One eq_refl)Pin)
(YdM s mid t bs tx(One eq_refl)Snap)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t /\Yce t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L);exact(Reject t LiveP L(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QdG1.

Module QdG2.
Import Qv1 QdM.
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
Import QaG0 QaVl Q5W QbKn QbzH QbGW QT Qb8 Qan Qap Qbg Qcc Qgx Qaj QaD QpV QQ QbS Qbp Qab QoB QJ Qag Qiv Qsh QkZ Qaa QN QG Qj3 Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkmH input ctxt s0 k op(h pre en mid:S)ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh(Yaz op))h ->
(op=244 \/op=250) ->
evaluate(YdN(Yh(Yaz op)),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh(Yaz op))h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->YG ev ->w2n rec+104<=w2n ev ->Yn5 en ev rec ->
YaK en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yo mid stop ->aligned 3 stop ->w2n stop<=w2n Yy ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot pre mid bs tx.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack & _) & _ & Arena)Fr Sep Log Cs N Hz Al Lim Front Before After LayoutPre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y7 en).
{ unfold Y7,YaL;rewrite <-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ycw5 en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_ & q & address & items & (_ & Cache) & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ycee input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
split.
- refine(YKn cacheTag pre mid top stop bs pl rows n bo arr tx log buf msg fence first ws kb X
Htop Hz Al(conj Growth Lim)Dom Byte _ Before After Mem LayoutPre).
intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- exact(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre mid top LayoutPre Htop Dom Byte Mem).
Qed.
End TrackCache.
End QdG2.

Module Qccx.
Import QdM.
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
Import Q5W QY QT Qia Qb8 QeJ Qan QaK Qcc Qgx QaD QaV Qbr QpV QQ QbS Qbp Qai QcO QJ Qac QdG1 QdG2 Qiv QkZ Qaa QN QG Qjp Qad Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkmF input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot s x bs tx in
(forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\(result=None ->Yj pre ev 88=Yj s ev 88)) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_ & _ & Chain)N Inv Hp Layout Prefix.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YkmE cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & _);exact(conj Bank Q).
- intros pre en mid E Data At Args Launch Live(Q & Snap) (v & Ret)Fin.
destruct(Hp v Ret)as(stop & Ptr & Al & Max).
pose proof Live as((Ex & Obs) & _).
pose proof(Yei pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yn5 en ev rec).
{ intros p Cell;apply(YM9 s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite <-(proj2(proj2(Prefix pre None E I))eq_refl).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaK en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yo4 s en ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yo mid stop)by(change(Yo(Yl mid)stop);rewrite <-Fin;exact Ptr).
destruct(YkmH cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X
D(Yn _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N End Al Max Front Before After Q)as(Pin & Post).
exact(conj Pin(Ycb s pre mid bs tx Snap Post)).
Qed.
End TrackCache.
End Qccx.

Module QKD.
Import Qv1 QdM.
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
Import Qma QDj QLW QKJ QWK QY QT Qel Qb8 QeJ Qan QaK QZ Qap QbV Qcc Qgx QbQ QaD QaV QhE Qbr QpV QQ QjR QbS Qab Qai QcO Qao QJ Qbv Qac Qag Qof Qccx Qiv Qw4 QkZ QN QG Qet Qk5 Qad Qaw Qae Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yayv(s:S)ev rec i:
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
(i=88) ->let a:=(ev+n2w i)%w in
Yls ev rec a /\Yen ev rec a /\YKO ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.

Local Opaque evaluate Yi guestAst.

Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\YoX h x ev).
Definition YS0(x:S):=
((Ykc h x bs tx msg fence first ev rec(ev+n2w 88)%w /\Extra x) /\Yab x ev /\Y7 x) /\
record_words h x rec.

Definition Ya9w(root:prog 64)site f args:=
forall x p ls rt rv z,reached root h site x ->YS0 x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
Yaf rv ->YS0 z /\QdM.account_snapshot x z bs tx.

Lemma YkmG f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw h ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab h ev ->Y7 h ->Layout h ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
Ya9w(YdN(Yh f0))site f args) ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\Layout pre /\QdM.account_snapshot h pre bs tx /\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(Yayv h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\QdM.account_snapshot h x bs tx).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(YzH cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_ & Dom & Byte & Low).
exact(Ycb h x y bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ykc h pre bs tx msg fence first ev rec a /\Tracked pre) /\Yab pre ev /\Y7 pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch & Ext & Snap) & BG) & Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
exact(conj(conj(conj Wz(conj ExtZ(Ycb h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yja h bs tx)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i & I & ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.

Lemma YkmJ input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
Ya9w h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(YdN(Yh f0))site f args) ->
(Layout t /\QdM.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Wr.
refine(YkmF cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp _).
intros pre result E Fl.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Ah:Y7 h)by(unfold Y7,YaL;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
destruct(YkmG h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind
(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yei s h ev rec MG(proj1 Inv))Before After
(Yej s h ev MG Buf)Ah
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)
Wr E Fl)as(L & Q & Snap & Log).
refine(conj L(conj(conj Q(Ycb s h pre bs tx
(YdM s s h bs tx Eq(Yja s bs tx))Snap))_));intro;rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
Qed.
End TrackCache.
End QKD.

Module Qad8.
Import QTD Qajh QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QvN Q8M QfR QUK QaJj QJt QDP Qas QY QT QcK Qap QaD QaV QsK Qkl QQ QJ QKD QnA QN Qar Qam Qae Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YbVb(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped x ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YEg(set_locals ls(dec_clock x))ev ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z /\QdM.account_snapshot x z bs tx.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key(((Wx & Layout & High) & Bf & Ga) & Rx).
pose proof(proj1(proj2 Wx))as St.
destruct(Yayv x ev rec 88 Fr Gap St eq_refl)as(K & _ & Unt & Lev & Cell).
set(a0:=(ev+n2w 88)%w)in *.
assert(Clear:Yel ev rec a0).
{ refine(conj K(conj Unt(conj Lev _)));unfold a0;split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Layout as(Rt & item & address & items & (Placed & Cache) & Gaps & Loc & High0 & Saved & Sep).
assert(Seed:Yt7 x bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)ev rec a0 x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y2i x bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)x z ev rec a0 args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as(((Pres & Stack & Bank & Keep) & (R & C) & _) & BG).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body). }
pose proof(proj1(proj1 St))as Act.
pose proof(YMF x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)as Ry.
pose proof Ry as(a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf en bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj en ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
pose proof(QJt.warm_address_above en z ev a hp addr rv Fr M Act S168 Row Hp Lim Arg Body)as Above.
assert(S152:Yj en msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
split.
2:{ exact(Ycb x en z bs tx
(YdM x x en bs tx eq_refl(Yja x bs tx))
(YfhP en z ev bs pl rows n bo arr tx log builder msg fence first a addr rv
Fr RM M Act S168 S152 Arg Body)). }
split.
2:{ exact(YpK h x z rec Rx(YPK x z ev rec St Gap Above)). }
split;[|exact BG].
split.
- split;[exact(YpL h x z _ _ _ _ _(proj1 Wx)Pres)|].
exact(conj Stack(conj Bank(eq_trans Keep(proj2(proj2(proj2 Wx)))))).
- split.
2:{ intros q End;rewrite <-(High q End);apply Above;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;change(w2n Yy)with scratchStart;lia. }
destruct(Pres X Rt)as(more & T & Inc).
split;[exact(Yd8 z bs tx msg fence first X more T Inc)|].
exists item,address,items;refine(conj(conj _(C ws item kb Cache))(conj Gaps(conj Loc(conj High0(conj(R items Saved)Sep))))).
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Low & Top).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Bound;apply(Ye7d en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M Act Fr Ry Arg Body Low Top q);lia.
Qed.

Lemma Yfyb(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped x ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YEg(set_locals ls(dec_clock x))ev ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key Inv.
exact(proj1(YbVb h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r
M Fr Gap Before After Root Enter Body Fl Key Inv)).
Qed.
End TrackCache.
End Qad8.

Module QaeV.
Import Qas QTD Qajh QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qig QaiZ Q8M Qom QY Qah QhS QZ Qap Qxp QaD QaV QQ QjM Qv3 Qao QJ QKD Qsh QN QdO QG Qad Qam Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ybop(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t /\QdM.account_snapshot x t bs tx.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R & Sx & Bank & Cell) & Layout & High) & Bf & Ba) & Rx).
pose proof(YpK h x t rec Rx(Y1T start x t site ev rec args p ls rt r Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl))as KeepRec.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split.
2:{ pose proof Layout as(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _).
refine(Y3D x t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom Be _).
intros a _ End _ _;apply Low;exact End. }
split;[|exact KeepRec].
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 \/ i=168 \/ i=176 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split;[|exact(conj Bz Az)].
split.
2:{ split.
- pose proof Layout as(_ & item & address & inner & (_ & (hp & Ptr & Al & Max & _) & _) & _).
assert(Pt:Yo t hp)by(unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr).
refine(YKn cacheTag x t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Pt Al(conj(N.le_refl _)Max)Dom Be _ Before After _ Layout).
+ intros key[<-|[<-|[<-|[<-|I]]]].
4:exact(Yao _ _(proj1 ws_pointer_after_init) (YcX,u) (proj1 M)eq_refl _ _ Body).
4:apply K;cbn in I|-*;tauto.
all:match goal with |- FLOOKUP _ ?key=_ =>
destruct(proj1(Forall_forall _ _)expand_counter_frame key ltac:(cbn;tauto))as(Closed & Ok);
exact(Yao key Ya34 Closed(YcX,u) (proj1 M)Ok _ t Body)end.
+ intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia.
- intros q End;rewrite <-(High q End);apply Hz;[lia| |];intro E;subst q;rewrite Off in End by lia;lia. }
split.
- refine(YpL h x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(YsX x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|rewrite <-Cell;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.

Lemma YhRK(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After Inv.
exact(proj1(Ybop start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r
Cs Root Here M Fe Gap Enter Body Fl Before After Inv)).
Qed.
End TrackCache.
End QaeV.

Module Qbn0.
Import QdM.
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
Import QT Qkb QeJ Qan QaK QbV Qcc Qgx QbQ QaD QaV QQ QbZ QjR QbS Qab Qai QcO Qao QJ Qac QaeV QKD Qiv QkZ Qaa QG Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkmK input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
reached(YdN(Yh f0))h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
Q x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z /\QdM.account_snapshot x z bs tx) ->
(Layout t /\QdM.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q Wr.
refine(YkmJ cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args Name Here x p ls rt rv z Visit Ix Enter Body Good.
destruct(YgN Yhe _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' & Path & Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ymf in Name;cbn[YhZ List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
exact(Ybop cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(Yn _ _ _ _ _ _ Hit At)
Ix Enter Body Good(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qbn0.

Module QafD.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem YbMY(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yi7 op=f0 ->
mapped e ->Yl e=Yl(YaY s(n2w op)) ->
YG ev ->Yaw s ev rec ->Y7 s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->
YrM(Yn0 op)z P) ->
forall site x args p ls rt,reached(YdN(Yh f0))e site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
YfD x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
YEg(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YaZ7 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(YclH op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(YbqS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y60 _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:YEg(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Ygx op)site)eqn:Mk.
- apply YbaV in Mk;subst site;destruct Here as(_ & <-).
apply(Y4r x ev ls Fe(proj1 Px));exact(Y4K x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YaQ3 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(price_setup_route op Op)
z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid & Price & Tail).
destruct(YbqS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz price_site Ybwi price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm & _).
destruct(YdNn(Yagz op)_ z mid x(Ygx op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(YauH op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(Y4K x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.

Lemma YkmI input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yb1 x z bs tx msg fence first /\Layout z /\QdM.account_snapshot x z bs tx) ->
(Layout t /\QdM.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Yi7 op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YkmK cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YbMY s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_ & _ & _ & _ & R) & Key).
exact(YbVb cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydv YhZ f=true /\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(Ybed input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)
as(((Sz & _) & Bz) & Keep).
enough(Result:Yb1 x z bs tx msg fence first /\Layout z /\QdM.account_snapshot x z bs tx).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YpL h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(YsK s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(YdN(Yh f0))h site x)in At.
rewrite <-Lf in At,Root,Cbk.
refine(YajE input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QafD.

Module Qab6.

Import QTD Qaa6 QdM.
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
Import Qwh QaaU QPW Qb9 Qas Qcj QT QU QGP Qm7 QeJ QaK Qap Qcc Qgx QbQ Qaj QaD QaV QZh Qsb Qadp Qte QWe Qag0 QpV QKZ QQ QbZ QbS Qab Qai QcO QJ Qcn QeR QfY Qac QafD Qof Qakm Qakn Qiv Qsh Qaa QaG QN QG Qaz Qad Qam Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YhRI input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yiu ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
YG ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
YN4 ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(Yiu,ex)=(Some(panSem.Return v),ef) ->
Yds cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb1 ex ef bs tx msg fence first /\
Yds cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target & Sponge & Order & (RM & Cache & Idx) & Addr & Target)Run Seed.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
split.
{ intros own R;exact(proj1(YgOH X input ctxt s0 k ex ef v lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run own R)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Layout:=fun x:state 64 HostMemory.HostMemory=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(YZ4 ex ef v(fun y=>rjbL ex ev rec y /\Layout y /\account_snapshot ex y bs tx)Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx & Fx & Snap);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|exact(Ycb ex x y bs tx Snap(Y6F x y bs tx(f_equal fst E)Dom B))].
refine(Yb8t cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx & Fx & Snap);split;[exact(YcnA x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp & stop & [H Ptr Al Bounds _ _ Dom B Keep] & Keys & _).
split.
2:{ pose proof Fx as(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & A & _) & _) & _).
refine(Ycb ex x y bs tx Snap
(Yaf9 x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-;exact(Keep a End). }
refine(YKn cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached Yiu ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yb2z input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(YoF ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdD ex en _ _ eq_refl Idx)Order eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{ destruct(proj2(YeeY cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X
D Sys(Yn _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work
(ex_intro _ target(conj Sponge(conj Order(conj
(conj(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(YiI ex en _ _ eq_refl Cache)(YdD ex en _ _ eq_refl Idx)))
(conj eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz & Wz).
exact(conj Lz(Ycb ex en z bs tx
(YdM ex ex en bs tx eq_refl(Yja ex bs tx))Wz)). }
exact(conj W(conj Buf(Yae7 input ctxt s0 k lower en z ec _ D U P Re YbF1 YbF0 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ybb3 input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yb1 x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
destruct Enter as(vs & _ & Found & _).
enough(Post:Yb1 en z bs tx msg fence first /\Layout z /\account_snapshot en z bs tx).
{ exact(conj(YeA x en z _ _ _ _ _(Ya1 x en _ _ _ _ _ eq_refl)(proj1 Post))
(conj(proj1(proj2 Post))(Ycb x en z bs tx
(YdM x x en bs tx eq_refl(Yja x bs tx))(proj2(proj2 Post))))). }
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YeeY cacheTag input ctxt s0 k lower s en z rv bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Index Eval Len).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YhRI input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Index Eval Len).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YaQr en z ex C Eval).
Qed.

Lemma YhRH input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yb1 x z bs tx msg fence first /\Layout z.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
destruct(Ybb3 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index)
as(Res & Post & _).
exact(conj Res Post).
Qed.

Lemma YkmD input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
(Layout t /\QdM.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena builder RM Lay Links W1 W2.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(YkmI cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 _).
exact(Ybb3 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap).
Qed.
End TrackCache.
End Qab6.

Module QaLu.
Import QFc QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QvZ Qf3 Qas QeJ QaK Qa1 Qca Qcc QbQ Qaj QNK QQ QbS Qab Qkv QlB Qai QJ QfY Qac Qab6 QgK Qof Qje Qi0 Qiv QuO QA1 QaR QN QG Qet Qad QpW Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgJG input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybj(Ya2(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yl y=Yl u ->YZ y bs tx msg fence first owns ->
receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yab x ev ->Y7 a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop & _ & _ & _ & Ptr & Al & Max & _)
(_ & _ & Before & After & AW & Core & _ & Journal & _)Store Chain N Inv Buf Arena K Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM & Links & W1 & W2).
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & Fit & _ & _ & _ & _ & Bs & Ts & _).
pose proof(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)
as(_ & w & old & _ & Work & _ & _ & _ & Cache & _).
pose proof Seed as(_ & item & _ & _ & (_ & Pref) & _).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> & _).
destruct Chain as(E & Cur & Spill).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;right;now right).
refine(YeEb cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YkmD cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed
(Yej x a ev eq_refl Buf)Arena RM Lay Links W1 W2).
intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yo(Yl t)stop);rewrite <-(Fin v R),<-End;exact Ptr.
Qed.
End TrackCache.
End QaLu.

Module QatE.
Import QZj QaFJ Qv1 QdM QNS.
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
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YfrE sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yec d ->reached Yec d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yec d p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA boot))YaD).
{ intros p u Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3z input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y3A input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(Yap2 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High & Order & _ & Before & After & _).
pose proof(Yarz s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb2 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z /\Yb1 g z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0m input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb2 g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).

pose proof(Yarz g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ YeJ g bs ca \/
YeR g tx 8 20 ca /\YeR g bs 72 20 ca).
{ destruct(YvE bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(YfL g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(Yax9 input ctxt initial k lower Yec d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ycb s g z bs tx(YdM s s g bs tx E(Yja s bs tx))
(Y7O input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Snap).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb2 z u _ _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(Yam _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yam _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(Yap2 input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ycb s z u bs tx Snap
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKn cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(ReadTx:Yol tx ca \/Yb4 u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
destruct(YbRP u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & Move & _ & Early).

assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(YkR u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(YbcK bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot u last v ca inner ws item kb
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YMD _ _ _ _ _ _ _ Ku)Body)as(Slast & Rend & Cend).
split;[|exact(YdM s last t bs tx End(Ycb s u last bs tx Su Slast))].
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
split;[exact(Move sel RT)|].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(YgX u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.

Theorem YdAk sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->w2n(YE bs)+64<=w2n log ->
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed & Base & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Root)as(q & st & Q & Init & From).
pose proof(Yc9 Yd6 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(YfrE sel ws kb input ctxt initial k st s t ca lower bs pl rows n bo arr tx log buf msg fence first ret
D Init(Yn _ _ _ _ _ _ From Rd)U P M I Addr K J Floor Call Time Seed).
Qed.
End TrackCache.
End QatE.

Module Qauu.
Import QatE QdM Qv1.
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
Import QbL QZi QhC QzY QeD Qb9 QeH Qas QT QU Qke Q7d QKT Qas0 QAZ QakI QmD QaK Qap Qbu QaD QaV QsK QQ QbZ QeV Qab Qai Qao QJ Qcn Qac Qald QaX7 QatR QIs QarU QaqW Qof Qap5 Qis Qaa QN QdY Qa3 QG Qaz.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YfKi sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=YcN /\root=before_mark YrQ YcN) ->
reached Yby en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YG1 h child msg) ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha root h(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child & Packet)
site args Here x p ls rt r z Route(Live & Bundle & Snap)Enter Body Fl.
split;[exact(YcM5 input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank & Quiet & Words & Ix & Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YMU x site _ args p ls rt Here Enter)).
- exact(proj2(YrB a u h x z YrQ YcN site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(YaCC hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(YaPG h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(YbcV x child bs pl rows n bo arr tx log builder msg fence first
(Yau1 h x child msg Packet Gas Names)Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[QZi.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:QeD.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb2 x c _ _ _ _ _ _(Qb9.Ya1 x c _ _ _ _ _ eq_refl)Created)).
destruct(YdAk cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv
D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(Ycb a x z bs tx Snap
(Ycb x c z bs tx(YdM x x c bs tx eq_refl(Yja x bs tx))Step))).
Qed.

Theorem Yiig sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
let Q:=YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists m last,reached Yby en YcN m /\Q m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last /\
(exists child,YG1 m child msg) /\
(forall site args,YJ site(strlit "increment_nonce")args ->
Yha(before_mark YrQ YcN)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:Y3S en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached Yby en Ygs w ->YakW msg a w ev).
{ intros w At;exact(proj2(YaYN input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcN) ->
exists child,YG1 h child msg).
{ intros branch h At Kind;refine(Ya70 msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YaxQ msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YfKi sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R Body Low M Fr Gap)as Nonce.
destruct(YkEM cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcN m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End TrackCache.
End Qauu.

Module QasO.
Import QatE QdM Qv1.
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
Import QhC QPW Qci Qr1 Qas QzH QjN Qkg QkI Qqi QT QU Qke QaaD Q7d QAZ Qamf Qkb Qau QmD QaK Qap Qbu Qaj QaD QaV QBF Qbr QaM QQ QeV Qab Qai QfO Qao QJ Qcn Qac Qag QauT QIs Qauu Qas1 Qof Qis Qaa QN QkW Qa3 QG Qaz QRJ QnL.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark YrQ YcN).

Lemma YfJG sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->
Yha(before_mark mark body)h(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live & Bundle & Snap)Enter Body Fl.
split;[exact(YcMS input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix & Quiet & Words & Idx & Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgN mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(YwH _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YaM5 start a Yz lower site' x args Map
(Qau.Yad _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(YIp(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(YUk(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(YOX(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
split;[|exact(Ycb a x z bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(Yb8t cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YAR x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.

Theorem Yelg sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
let Q:=YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists h z w last v,reached Yby en YcN h /\Q h /\Yl t=Yl z /\
evaluate(YcN,h)=(r,z) /\reached YcN h Yhr w /\Q w /\
evaluate(Yhr,w)=(v,last) /\Yl t=Yl last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(Yiig cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaU v ->Q pre).
{ intros pre v Prefix Good.
refine(YaUm cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h pre _ v YRf
Ybz4 Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YfJG sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first YrQ YcN site args
D Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path YrQ(Seq Yhr(panLang.Return(panLang.Const(n2w 1))))w YcN h /\
reached Yby en(Seq Yhr(panLang.Return(panLang.Const(n2w 1))))w /\
evaluate(Seq Yhr(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(YCt _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
exact(Ya3r cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After z t Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(Ya3r cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre w Fr Gap
(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(YcbF w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End QasO.

Module QbHF.
Import Qv1 QdM QZj.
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
Import Qkh Qa61 QDj QPl QbjO Qbdw Qaxv QKJ QbuE Qan Qap QbQ QaD QbY QQ Qab Qiv Qsh QN Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YbpX(x:S):=
(((Ykc e x ev ev ev ev ev ev rec watch /\
(Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot e x bs tx)) /\
Yab x ev /\Y7 x) /\record_words e x rec).

Lemma YfKq second early:
w2n rec<=w2n watch ->mapped e ->YbY e Yc3 Yc2 YF ->w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y1H(creation_cut early second)e(YbpX).
Proof.
intros Level M Layout Floor Fe Gap Front Before After.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yaa hp size)).
{ destruct I as((((_ & Cell) & Ix & Snap) & Buf & Ga) & Words).
destruct(YbZA x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
assert(Iz:Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YKn cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qkh.YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
assert(Sz:QdM.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ycb e x z bs tx Snap
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz Sz))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YaUu e en second _ M Layout(YaNn early second e en f args Visit))as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(YaSR x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Ya3l entry z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
- exact(Ya3k entry z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QbHF.

Module QbKT.
Import Qv1 QdM QZj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QLy QJ3 QeD Qas QY QT QaRj Qbiy QbuD QaKl Qm7 Qan QaK QZ Qap Qaj QaD Qhk QUu QpV QsK QQ Qa6 Qsk Qn5 Qab QXQ Q8P Qai Qao QJ Qbv Qcn QbHF Q0T QaUJ Qof Qnu Qaa QN QkW QG Qam.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YfJV sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Yh guestFn_op_create)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->YJ site(strlit "get_account")args ->
YcC(creation_prefix false)e(YbpX cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie & (Idx & Target) & _)Level Here x p ls rt r z At((((_ & Cell) & Seed & Snap) & Buf & Ga) & Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Ya7U input ctxt s0 k lower a u e x ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yaje start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(YrB a u e x z YiY(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(Ya3s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct(Ybdn start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom & Byte & Keys & Writes) & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yh2 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YHS input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key /\ YeJ c bs key \/
YeR c tx 8 20 key /\YeR c bs 72 20 key).
{ destruct(YvE bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(YfL c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(Yog c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left]. }
destruct(YbXZ input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items key rv ws item kb
D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post & Next).
split.
2:{ exact(Ycb e x z bs tx Snap(Ycb x c z bs tx
(YdM x x c bs tx eq_refl(Yja x bs tx))
(Y7O input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor(proj1 Ic)key Mode Addr))). }
split.
+ exact(proj1(YaoD sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(YvE bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QbKT.

Module Qat1.
Import Qv1 QdM QZj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QLy QaeS Qaxv QeD QWK Qas QaKl Qkb Qau Qel QeJ Qan QaK Qap QbQ Qaj QaD QaV QhE QawO QbY QUu Qbr QvG Qte QpV QQ Qa6 QbS Qab Qai Qao QJ Qcn Qac Qag QaeV QbKM QbKT QbHF Qof QKD Qbj3 Qiv Qw4 Qaa QN QG Qv7 Qaw Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec q ->
YbpX cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YbpX cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_ & Cell) & Bundle & Snap) & Buf & Ga) & Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YaG5 start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz & Bz & Az).
pose proof(Yer0 start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(Yayv x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_ & _ & _ & _ & Slot).
assert(Id:YeG x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(Ybop cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After
(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))
as((((_ & Stored & _) & _) & _) & Step).
assert(Empty:YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Ycb e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.

Lemma YiiU sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
forall q,Yel ev rec q ->Yen ev rec q ->cellP e ev rec q(memory e q) ->
YbpX cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot e x bs tx).
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0(Old & Snap);split.
- exact(YzH cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_ & Dom & Byte & Below) & _).
exact(Ycb e x z bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)). }
refine(YaTR e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(YfKq cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)
e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(YgN YiY _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf
Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+ exact(YfJV cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:YeG e e ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yja e bs tx)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma YekQ sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
Yds cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor & Order & Ix & _)Target pre r Run Flow.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YjR e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.Ydg in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YiiU sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)
as(((_ & Stored & Snap) & _) & _).
exact(conj Stored(Ycb a e pre bs tx(YdM a a e bs tx Ea(Yja a bs tx))Snap)).
Qed.
End TrackCache.
End Qat1.

Module QbHG.
Import QdM Qv1.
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
Import Q0F QhC QEr QK8 QeD QKJ QPW Qas QY QU Qke Qamg Q7d QWA QAZ QeJ QmD Qan QaK QbQ Qaj QCD QaD QaV QhE QQu Qbr Qsb QvG Qte QQ QbS Qab Qai Qcf QJ Qcn Qac Qag Qao4 Qap6 QIs QasO Q8V Qat1 QzO Qof QIz QadX Qiv QeX Qaa QN QG Qaz Qv7 Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma YifO sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(YE bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
YHD d e ev rec ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) ->
(forall w last v,reached Yz a Yhr w ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->evaluate(Yhr,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
Yds cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot w last bs tx) ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_ & _ & Setup)Run Flow Sender Child.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YekQ cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
pose proof(YaUq root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YO0 e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:YMA a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre & Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(YdM a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(Yby,en)=(rr,mid) ->Yaf rr ->
(Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot a mid bs tx) /\
(Ya0 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(Yelg cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init(conj Ben Sen))BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yp7 rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(YaYM input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_ & Ret)|(_ & Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct(Child w last v(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))
Iw Launch Test ChildCase)as(Blast & StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast)
(YdM a last mid bs tx Exit(Ycb a w last bs tx(proj2(proj2 Iw))StepChild))). }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ destruct(Step _ Throw eq_refl)as((Pin & Snap) & _).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin)
(YdM a mid t bs tx Back Snap)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:Yl post=Yl mid)by exact(QWA.frame_set_var mid _ val _).
assert(Out:Yds cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out))
(YdM a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid & Smid) & Alt).
pose proof(YdM a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex & E)]].
* assert(Mp:mapped post)by exact(YP _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
(YhF mid post ev rec(f_equal(@Yx HostMemory.HostMemory)F)St)Tail Go)as Refund.
exact(conj(Yb8t cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost)
(Ycb a post w bs tx Spost
(YeRw cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
* injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r post w _ Hs Tail)as(ret & ->).
split;[|exact(YdM a post w bs tx ltac:(rewrite(QCD.started_skip post w ret Hs Tail);reflexivity)Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(QCD.started_skip post w ret Hs Tail);reflexivity)Bpost).
* discriminate E.
Qed.
End TrackCache.
End QbHG.

Module QWN.
Import Qv1 QdM.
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
Import QIQ QaPh QyV QMx QacN Qas QcA Qah Qcr Qau Qc5 Qan Qap QaE Qaj Qcu QaD QfE QQ QhN QQN QdW Qaf Qao QJ Qbv Qiv Qsh Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma Ygzx input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
sourceBase<=w2n bs ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p(fun u=>(Ready u /\Step u) /\account_snapshot p u bs tx)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At((Init & Old) & Snap)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop & End & Span).
assert(Range:Yf4 en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yad _ _ _ D)as Base.
assert(Pure:YhO YgL=true)by(vm_compute;reflexivity).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(YgL,en)Hit Pure _ _ Run(YZo r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_ & item & address & inner & (_ & Cache) & _).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
exact(Yair input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(Ycb p x y bs tx Snap
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].

split.
- exact(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x YgL ls rt r y At Init Enter Run Flow).
- refine(YKn cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(Yao _ _ Cl(YgL,en)C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End QWN.

Module QWO.
Import Qv1 QdM.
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
Import QIQ QaFT QaCL QyV QaM0 QMx QaNs Qas QeL QT Qah Qcr Qc5 Qj7 QZ Qap Qko QaE Qaj QaD QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag Qiv Qw4 Qsh QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma Yj21 input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y /\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
split;[|exact(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(YKn cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(Yao _ _ C(Yh guestFn_emit_transfer_log,x)(proj1 Mx)B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma Ygzq(x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init & Old);split.
- exact(YaPV pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(YzH cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma YgAo input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t /\account_snapshot p t bs tx) ->
(forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p(fun u=>Both u /\account_snapshot p u bs tx)site(strlit "run_precompile")args) ->
Both z /\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YbMx as Check.
set(Tracked:=fun u=>Both u /\account_snapshot p u bs tx).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte(Ix & Sx);split;[exact(Ygzq x y Eq Dom Byte Ix)|].
exact(Ycb p x y bs tx Sx
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y(proj2 Ix)Dom Byte
(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(YtX prologue p Tracked Data YFt _ Mp _ Check p r z(reached_root _ _)(conj Init(Yja p bs tx))Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y1u f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At(Prev & Sx)Enter Body Good.
assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcG x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
destruct(Yj21 input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F Before After TablesX
(proj2(Ygzq x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body)as(Pin & Snap).
split;[split;[|exact Pin]|].
+ exact(YcuW pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+ exact(Ycb p x y bs tx Sx(Ycb x(set_locals ls(dec_clock x))y bs tx
(YdM x x(set_locals ls(dec_clock x))bs tx eq_refl(Yja x bs tx))Snap)).
Qed.
End Prologue.
End TrackCache.
End QWO.

Module QWC.
Import Qv1 QdM.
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
Import Qig QT Qah QeO QfF Qce QZ QbF Qap QaE QaD QbK QaV QQ QdW QJ Qac Qof Qiv Qw4 Qsh Qni QN Qaer QmS QwQ Qad.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Local Lemma paid_start_frame(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.

Lemma YgAP(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Step z /\account_snapshot en z bs tx) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t /\account_snapshot s t bs tx.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before /\account_snapshot s before bs tx).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin & Snap).
exact(conj(paid_start_frame z before S0 Pin)
(YdM s z before bs tx S0(Ycb s en z bs tx
(YdM s s en bs tx Entry(Yja s bs tx))Snap))).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(YsT st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
destruct(Keep en z _ Site Entry B eq_refl)as(Pin & Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Hu:Yo u hp)by(unfold Yo;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(YdM s u before bs tx Res(Ycb s st u bs tx
(YdM s z st bs tx Hst(Ycb s en z bs tx
(YdM s s en bs tx Entry(Yja s bs tx))Snap))
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(YKn cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H Hu Al(conj(N.le_refl _)Lim)D Byte _ Before After _ Init).
+ intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,st)(proj1 Mst)eq_refl _ _ Hand).
4:exact(Keys _(or_intror(or_introl eq_refl))).
4:exact(Keys _(or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt"));
refine(Yao _ allow _((Yh guestFn_frame_exception),st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+ intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R & Prev & Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(YdM s last t bs tx End(Ycb s before last bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(YzH cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End QWC.

Module QWP.
Import QdM Qv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QhC QJu QTX Qb9 QNR Qht QeH Qas QY QT Qah Qau Qc5 QaK Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qcn Qiv Qw4 QS4 Qaa QaR QN Qaq QdY QG Qaz Qby.
Import Qnt QNS.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem YhjF buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Yds cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Yba start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiV en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiV en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YZ t bs tx anchor fence first X ->Step t /\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb1 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/YiV en block tx anchor fence first key ->
YcL block key \/YiV m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YqK en m _ _ _ _ _ _ Preserve K)]. }

intro Rt.
assert(Input:Yds cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YzH cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_ & item & address & inner & Place & Gap0 & JGap & High & Rows & Sep).
assert(Gap:YuH j inner item).
{ intros b0 len c size[(-> & ->)|(q0 & I & Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(Yffh input ctxt s0 k ws item inner m t v lower buf address(Yss tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey(conj Rows Place)Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as((Next & Post) & Snap).
split;[|exact(Ycb en m t block tx
(YZ0 cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom
(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same))Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.

Theorem Yffl buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Yds cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Yba start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Yb4 en bs tx anchor fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YZ t bs tx anchor fence first X ->Step t /\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(YhjF buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To
(YMD _ _ _ _ _ _ _ SR) (YMD _ _ _ _ _ _ _ RR)).
Qed.
Theorem YlB7 buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Yds cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Yba start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiV en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiV en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YZ t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(YhjF buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.



End TrackCache.
End QWP.

Module QcMn.
Import Qv1 QdM.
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
Import QIQ QhC QzY QSu QV3 QS8 QSv QE0 QVv QMx QeD Qb9 Quw QeH Qas QY Qgg QT Qah Qdd QU QMa Qcr Qc5 Qj7 Qan QaK QZ QbF Qap Qbg QaE Qaj QaD QbK QQ QbZ Qab Qai QC6 Qaf QBe QJ Qcn Qac QTf QIs QWM Qof QWN QWO QWC QWP QIz Qiv Qw4 Qsh Qaa QN QkW QdY QG QQG Qad Qbl QaT Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma Ykyo input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Step entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Ycv bs tx msg fence first entry recipient ->
Step final /\account_snapshot entry final bs tx.
Proof.
intros D start U P R Work Front Before After Bundle Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgAP cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YD p child)by(change(YD(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yajf input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(YcVS input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)Key)as Rel.
pose proof(pinned_frame cacheTag entry p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Bundle)as Initial.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YgAo cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _
(Ygzx cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Before After))).
- change(YgE(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yahv input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Yffl cacheTag buf ws X kb input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit Work Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
Key site s args b ls rt Reach Here Enter outcome t Call Good
(proj1(Rel site s args b ls rt Reach Here Enter outcome t Call Good X(proj1 Initial))))as(Pin & Snap).
split;[split;[|exact Pin]|exact Snap].
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma Yiho ws kb sel input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached Yz a YfJ z ->
YVe z ev rec m(n2w 2) ->YiE z(strlit "csnap"::Yfw) ->
Y7 z ->YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z ->
Yu0 z msg ->evaluate(YfJ,z)=(Some(panSem.Return v),last) ->
Yds cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot z last bs tx.
Proof.
intros D boot builder Work Front Before After U P Site DRun Time Fr Sep J0 Reach(_ & Ez & Cz & Cm & Kind)Sc Arena((Bank & _ & _ & Ix & _) & Bundle & Previous)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YTq z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & _ & _ & Room & Ptr & _).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
destruct(YeK z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ybp0 Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Other & Call & End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At DRun Call)).

assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbN _ _ _ _ At);symmetry;exact(YbN _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Id:YmC entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold YfO;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:Yds cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(Ykyo entry bs pl rows n bo arr tx log buf kb ws sel msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P(Yn _ _ _ _ _ _ Site At)Work Front Before After Placed Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke))as(Fin & Snap).
assert(Dlast:memaddrs last=memaddrs final)by(now rewrite Dl,Df,De).
assert(Blast:be last=be final)by(now rewrite Bl,Bf,Be0).
assert(Older:forall q,w2n q+8<=scratchStart ->memory last q=memory final q).
{ intros;now rewrite(f_equal fst End:memory last=memory final). }
split.
- exact(YzH cacheTag final last bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After
(conj(f_equal snd End)(conj Dlast(conj Blast Older)))Fin).
- refine(Ycb z entry last bs tx _(Ycb entry final last bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel final last Fin Dlast Blast Older))).
refine(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z entry hp Bundle H De Be0 _).
intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(YKn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia.
Qed.
End TrackCache.
End QcMn.

Module Qb4T.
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
Import QdV QaB QhC Qau2 QbYm QJu QcuA QvN QaJT Qaa4 QDP Qas QY QT QU Qbiw Qap4 QaK Qaj QaD QQ Qab QJ Qac Qag QbPL Ql0 Qa7j QdM Qaa QN Qaq QdY Qar QG Qaz QaO Qad Qbm QaT Qav.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem YcM3(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Yb4 s bs tx msg fence first addr ->
evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros builder M Before After I A K Run(R & item & address & L & (Placed & Cache) & Gap & J & High & Rows & Sep).
split.
2:{ rename M into Map,I into Ready,A into Addr,K into Safe.
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & TxRowsEq & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:Yv stored=Yv row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yv stored))in Stored;
change(Yj s tx 56=Word(Yv row))in Cell;congruence).
rewrite Val in Slot.
destruct(YkP s mid 56 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yv row))
by(change(Yj(Yl en)tx 56=Word(Yv row));rewrite Entry;exact Cell).
pose proof(Yeb s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx HostMemory.HostMemory)Entry)(f_equal(@memaddrs 64 HostMemory.HostMemory)Entry)(f_equal(@be 64 HostMemory.HostMemory)Entry)Ready)as LiveE.
refine(YdM s fin(empty_locals mid)bs tx Exit
(Ycb s en fin bs tx(YdM s s en bs tx Entry(Yja s bs tx))_)).
exact(YbAu en fin bs pl rows n bo arr tx log builder msg fence first created_row(Yv row)value
(proj1 LiveE)Member Ce Me T(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj K(conj V Body)))))). }
destruct(YQZ s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_ & Move & _).
split;[exact(Move sel R)|].
destruct(Ycsf s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next & Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(YkR s ws bs item(proj1 Cache)Placed))as Base.
apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(Ye0y s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.

Theorem Ydpu input ctxt initial k d(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot Yz d ->
reached Yz d(Yh guestFn_destroy_storage)s ->
w2n(YE bs)+64<=w2n log ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yb4 s bs tx msg fence first addr ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D boot builder Root Path High I K J Run(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Path)as Visit.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YaAg input ctxt initial k d s t bs pl rows n bo arr tx log builder msg fence first addr ret
D Root Path M I K J Run)as(_ & _ & (_ & Move) & _).

assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(YkR s ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(YUr input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 I)J)
as(Order & Buf & Before & After & Cap).
split;[split;[exact(proj1(Move sel RT))|]|].
2:{ exact(YfDY bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot s t ret inner ws item kb
Map Visit Base Span Gap Order High After I Buf Rows Cache Run). }
destruct(Ycij bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot s t ret inner ws item kb
Map Visit Base Span Gap Order High After I Buf Rows Cache Run)as(Rend & Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct I as(Rm & Idx & Floors & All).
destruct(Yc6y s t bs pl rows n bo arr tx log builder msg fence first ret
M Rm Idx Floors All Order Buf Before After J Cap Run)as(_ & _ & _ & _ & _ & Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End Qb4T.

Module Qa5U.
Import QatE Qb4T QdM.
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
Import QhC QzY QaJT QeH Qas Qks QY QU Qbiw Qap4 QMa Qbix Qan QaK QQ QbZ Qab Qai QJ Qcn QaX7 Qa5T Qof Qiv Qaa QN QdY QG Qaz.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YfKD sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YfX s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yb4 s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(YfX,s)=(None,z) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YUr input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
destruct(YaYh s z m ca(proj1 M)Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ync s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(YaAg input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(Ync b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(Yb2 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ync v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(Ya4 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(Ydpu cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb & Ab).
destruct(YcM3 cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv & Av).
destruct(YdAk cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r
D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf & Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Ycb s a b bs tx(YdM s s a bs tx A(Yja s bs tx))Ab)as Sb.
pose proof(Ycb s c v bs tx(YdM s b c bs tx B Sb)Av)as Sv.
exact(YdM s f z bs tx F(Ycb s e f bs tx(YdM s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End Qa5U.

Module Qbn1.
Import QdM Qv1.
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
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX Qof QIz Qiv Qw4 Qaa QN QkW QG QQG Qaz Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yijv sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
Yds cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot w last bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Journal((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YTq w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:YaHQ w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Ya48 msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(Ync w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
destruct(YfKD cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre
(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin & Snap).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite Bl,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
split.
- exact(YzH cacheTag z last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj(f_equal snd Data)(conj Dom(conj Byte Older)))Pin).
- exact(Ycb w s last bs tx(YdM w w s bs tx Frame(Yja w bs tx))
(Ycb s z last bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z last Pin Dom Byte Older))).
Qed.

Lemma Yelt sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->evaluate(Yhr,w)=(None,mid) ->
exists child z last rv,reached Yz a YfJ z /\
YVe z ev rec child(n2w 2) /\YiE z(strlit "csnap"::Yfw) /\
Y7 z /\YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z /\
Yu0 z msg /\evaluate(YfJ,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last /\account_snapshot w z bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yb4B w mid ev rec(proj1 Mw)(proj2(YbtL w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YbsQ input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YbE3 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(Yamy a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q & W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
destruct(YfKD cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre
(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin & Snap).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO(conj Exit(Ycb w s z bs tx(YdM w w s bs tx Frame(Yja w bs tx))Snap))))))))).
{ pose proof(proj1(YUr input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
split;[|exact(conj Pin(Ycb a w z bs tx Previous
(Ycb w s z bs tx(YdM w w s bs tx Frame(Yja w bs tx))Snap)))].
refine(conj Iz(conj Q(conj W(conj(Yarz z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YhT a w z _ _ _ _ _ _ Pack
(YhT w s z _ _ _ _ _ _(YnN w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YfJ z _ D Root Visit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End TrackCache.
End Qbn1.

Module QGJ.
Import QFc QdM.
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
Import QeD Qas QY QT QeJ QmD Qan QaK Qgx QbQ Qaj QaD Qte QQ QbS Qab Qai QJ Qcn Qac QbHG QcMn Qa5S Qbn1 QzO QaNA Qof Qiv QeX Qaa QN QkW QG Qaz Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yigi sel ws kb root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
eval a Yan=Some(ValWord(n2w op)) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
(op=240 \/op=245) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(Ye1 d)e ->
Yl e=Yl a ->YHD d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->Yjr a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot a u bs tx.
Proof.
intros D start builder Work High Front Before After Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(YeEb cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb sel Ma Before After(or_introl Op)Fetch Body _).
intros e t r At Eq Run Flow _.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Ye1 d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(YaNh input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St & _) & _) & _)|((v & Bad) & _)];[|discriminate Bad].
destruct(YeK t ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
refine(YifO cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r
D Work Front Before After Seed High Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros w mid v Hit Live Launch Test[->|(ex & ->)].
- destruct(Yelt cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site Hit Body Low Fr Gap Journal Live Launch Test)
as(child & z & last & rv & Vis & Bind & Keys & Ga & Lz & SeedZ & Call & Exit & Snap).
destruct(Yiho cacheTag ws kb sel input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv
D Work Front Before After U P Site Body Low Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)as(Pin & Step).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Pin)
(YdM w last mid bs tx Exit(Ycb w z last bs tx Snap Step))).
- exact(Yijv cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex
D Work High Before After U P Site Hit Body Low Journal Live Launch Test).
Qed.
End TrackCache.
End QGJ.

Module QaLv.
Import QFc QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YfJQ input ctxt s0 k lower(x u:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X0 owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybj(Ya2(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->YZ x bs tx msg fence first owns ->
receipt_journal a bs pl rows n bo arr tx log builder msg fence first ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yab x ev ->Y7 a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(Ye1 d)e ->
Yl e=Yl a ->YHD d e ev rec) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X0 ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X0 /\QdM.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op RuntimeAtX
(Tables & _ & Before & After & ActWarm & IxLive & CallerLinks & Jname & _)Store C Nest X Buf Arena K Target Chain Ready Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yej x a ev eq_refl Buf)as Pb.
pose proof(proj1 X)as Ex.
pose proof(Yqp bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & Fit & _ & _ & _ & _ & Bs & Ts & _).
pose proof(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)
as(_ & w & old & _ & Work & _ & _ & _ & Cache & _).
pose proof Seed as(_ & item & _ & _ & (_ & Pref) & _).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(Yigi cacheTag X0 ws kb root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first buf op
D Work KeyGap(proj1 Work)Before After Fetch U P Site Op Call Low Nest X Arena Pb Lay Target Chain Ready _ _ Jname Fields Rows Seed).
- rewrite !Ybo;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(Yxf a bs tx h msg fence first owns c floor r t(Ya1 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply Ybo|exact Ra].
Qed.
End TrackCache.
End QaLv.

Module Qahv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa25 QyJ Qa5z Qalb QUK QanJ Qcj Qpd QXl QSQ Qb8 QaK Qap QCX Qgx QQ QEI Qamd Qab Qb4z Qan0 Qao QJ Qac QbiA Qaa QaG QN Qy8 QS2 Qact Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem YcuU(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(YaY s(n2w op)) ->
YG ev ->Yaw s ev rec ->Y7 s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrM(Yey op)e P ->
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
YfD x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
YEg(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YaZ7 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YaVF op Op)as(Cut & Only & Scan & _).
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:YrM(YJN op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Ycva op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(YcuS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y60 _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:YEg(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Ygx op)site)eqn:Mk.
- apply YbaV in Mk;subst site;destruct Here as(_ & <-).
apply(Y4r x ev ls Fe(proj1 Px));exact(Y4K x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YaHw op e x site args Op M At Here Mk)as(-> & ->).
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e x delegated_warm(proj1 M)At eq_refl)as(mid & Price & Tail).
destruct(Yaxf op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm & _) & _).
destruct(YdNn(paid_tail op)_ e mid x(Ygx op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(Yaa7 op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(Y4K x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
End Qahv.

Module QaiK.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Q7M QyJ QeD Qb9 QR9 Qas Qxq Qcj QY QT Qkb Qax QeJ Qan QaK QZ QbV QCX Qcc Qbu Qgx QbQ QaD QaV Qte QWe QpV QQ QbZ QjR QbS Qab Q5G Q2s Qadc Qai Qao QJ Qbv Qac Qag QaeV Qad8 Qahv Q9Z QKD Qiv Qaa QaG QN QG Qad QS2 Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YePk input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(Yey op)h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->
Yb1 x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx) ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->QR9.sender_site site=true) ->
Ya9w cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark YbU(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(YPA input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Enter Eval Good.
destruct(YgN YbU _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' & Path & Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
exact(Ybop cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Wm:Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(YsK s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YcuU s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_ & _ & _ & _ & R) & Key).
exact(YbVb cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
pose proof(Yn _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YagZ x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz & _) & Bz) & Keep).
enough(Result:Yb1 x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YpL h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YUB f W Ne Nw).
- intro Kind.
refine(Yaai input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QaiK.

Module Qay8.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpD QbwN QXH QaeS Q8v QaEf Qa4m Qxq QT Qfq Qb8 QaK Qap Qbu QaE QWz QaD QaV Qbr QpV QaM QQ QbZ Qai QcO QJ Qac Qag Qof Qiv Qaa QN QG Qj3 Qaw Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yj2z input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot s x bs tx in
(forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->rjbL h ev rec pre ->Layout pre ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->Yrj pre t ev ->
Layout t /\Yce t).
{ intros pre((Ex & _) & _) (L & Snap)Tail.
destruct(YjR pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:Ykc pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[split;[exact(Yb8t cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L)|exact(Ycb s pre t bs tx Snap(YeRw cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path))]|].
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L).
destruct(Reject t LiveP L(YWC t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(Yrj pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybm,en))as[res z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Pin & Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Back Pin)
(YdM s mid t bs tx Back Snap)).
Qed.
End Loss.
End TrackCache.
End Qay8.

Module QaaE.
Import QKJ Qv1 QdM.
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
Import Qma QDj Q6R QR9 QWK Qxq QY QT Qb8 Qap QbV Qbu QbQ QaD Qbr QpV QQ QjR Qao Qbv QKD Qiv Qw4 QN Qaw Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque evaluate Yi guestAst.

Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\YoX h x ev).
Lemma YePj f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw h ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab h ev ->Y7 h ->Layout h ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->QR9.sender_site site=true) ->
Ya9w cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark YbU(Yh f0))site f args) ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\Layout pre /\QdM.account_snapshot h pre bs tx /\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(Yayv h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\QdM.account_snapshot h x bs tx).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(YzH cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_ & Dom & Byte & Low).
exact(Ycb h x y bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ykc h pre bs tx msg fence first ev rec a /\Tracked pre) /\Yab pre ev /\Y7 pre) /\
record_words h pre rec).
{ refine(Ya68 h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch & Ext & Snap) & BG) & Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
exact(conj(conj(conj Wz(conj ExtZ(Ycb h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yja h bs tx)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i & I & ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
End TrackCache.
End QaaE.

Module QbHH.
Import QPb.
Import QdM Qv1.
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
Import Q5W Q8v QR9 Qxq QY QT Qia Qb8 QeJ Qan QaK QbV Qbg Qcc Qbu QaE Qgx QbQ QaD QaV Qbr QpV QaM QQ QjR QbS Qab Qai QcO Qao QJ Qbv Qac Qag Qof Qay8 QaaE QKD Qiv Qw4 QN QG Qet Qjp Qj3 Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yj2C input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->QR9.sender_site site=true) ->
Ya9w cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark YbU(Yh f0))site f args) ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->rjbL h ev rec pre ->Yn5 en ev rec ->YaK en ev rec tail ->
Y7 en ->Qb8.Yaw en ev rec ->
(exists stop,Yo mid stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_ & _ & Chain)N Inv Hp Layout Seed Buf Arena Wr Push.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Ah:Y7 h)by(unfold Y7,YaL;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\(Layout pre /\account_snapshot s pre bs tx) /\Yj pre ev 88=Yj s ev 88).
{ intros pre result E Fl.
destruct(YePj cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind
(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yei s h ev rec MG(proj1 Inv))Before After
(Yej s h ev MG Buf)Ah
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)
Wr E Fl)as(L & Q & Snap & Log).
refine(conj L(conj(conj Q(Ycb s h pre bs tx
(YdM s s h bs tx Eq(Yja s bs tx))Snap))_));rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
}
refine(Yj2z cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & _);exact(conj Bank Q).
- intros pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live(Q & Snap).
pose proof(eq_trans Data0(eq_sym Same))as Data.
destruct(Hp v Ret)as(stop & Ptr & Al & Max).
pose proof Live as((Ex & Obs) & _).
pose proof(Yei pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yn5 en ev rec).
{ intros p Cell;apply(YM9 s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite <-(proj2(proj2(Prefix pre None E I))).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaK en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yo4 s en ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yo mid stop)by(change(Yo(Yl mid)stop);rewrite <-Fin;exact Ptr).
assert(Heap:Yk5 pre en).
{ destruct(evaluate_invariants _ _ _ _ E)as(D0 & _ & B0 & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
refine(conj(eq_sym(f_equal snd Data))(conj _(conj _ _))).
* rewrite D0,(proj2 Mh);exact(proj2(path_mapped _ _ _ _ Mh At)).
* rewrite B0;exact(reached_byte_order _ _ _ _ At).
* intros;now rewrite(f_equal fst Data:memory pre=memory en).
}
destruct Heap as(Glo & Dom & Byte & Low).
assert(Aen:Y7 en).
{ unfold Y7,YaL;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)).
}
destruct(Push pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live Log Cs Aen St(ex_intro _ stop(conj End(conj Al Max)))
(YzH cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj Glo(conj Dom(conj Byte Low)))Q))as(Pin & Next).
exact(conj Pin(Ycb s en mid bs tx(Ycb s pre en bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre en Q Dom Byte Low))Next)).
Qed.
End TrackCache.
End QbHH.

Module QbPM.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ Q5W Q8v QeD Qb9 QR9 Qas Qxq Qcj QT Qb8 QeJ QaK Qcc Qbu QaE Qgx QbQ QaD QaV Qte QpV QaM QQ QbZ QbS Qai QcO Qao QJ Qcn Qac Qag Qab6 QaiK QbHH QKD Qiv QaG QN QG Qaz Qj3 Qad Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma Yj2x input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(Yey op)h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
Yb1 x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx) ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->rjbL h ev rec pre ->Yn5 en ev rec ->YaK en ev rec tail ->
Y7 en ->Qb8.Yaw en ev rec ->
(exists stop,Yo mid stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr Push.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Yj2C cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena _ Push).
refine(YePk cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- exact(Ybb3 cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Names Other;tauto)Sender At Here Reach Bx Old Enter Eval Good Lz).
Qed.
End TrackCache.
End QbPM.

Module Qah0.
Import QZj QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QyJ Qb9 Qas Qxq Qcj QT Qpd Qkb Qm7 QSQ Qb8 QaK QZ Qap QCX Qgx QaD QaV QvG Qte QsK QQ QbZ Qab Qaez Qai Qaf Qao QJ Qcn Qac Qag Qaji Qai2 Qof Qiv Qaa QN QG Qam QS2 Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YdKO input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(Yey 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb1 x fin bs tx msg fence first /\
Yds cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X /\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(YrB a u e x fin YbU _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yaxe input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVs
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(YalZ _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfh z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YVW 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
assert(Keep:Yb1 inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YdP2 X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)). }
destruct(Yd9Y input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)_ ws item items
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next & Post) & Snap).
split;[exact(YeA x inner fin _ _ _ _ _(Ya1 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Ycb x inner fin bs tx
(YdM x x inner bs tx eq_refl(Yja x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qah0.

Module Qah1.
Import QZj QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QhC QyJ QJ3 QeD Qb9 QR9 Qas Qxq Qcj QT Qm7 Qb8 QaK Qap QaE Qgx QbQ Qaj QaD Qhk QaV Qte QsK QQ Qsk Qn5 Qab Q5G QaeA Q3P Qai Qao QJ Qcn Qac Qsv Q0T Qaic Qiv Qnu Qaa QaG QN QG Qam Qjh Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YdKP input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
sender_site site=true ->YJ site(strlit "get_account")args ->
forall x p ls rt r z,reached(Yey op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb1 x z bs tx msg fence first /\
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X /\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(YrB a u e x z YbU _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:YD e ev)by(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(YaRB op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix(YKb op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a x addr Reg Key)))as(key & Key & Arg).
assert(Res:Yb1 x z bs tx msg fence first).
{ intros own R;exact(proj1(Ycx8 X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix
(or_introl(YvE bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)). }
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).

destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YMZ bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old & Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key /\ YeJ en bs key \/
YeR en tx 8 20 key /\YeR en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:YdQ en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left]. }
left;exact(YfL en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(YkJ en bs tx msg fence first key
(Yb2 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))). }
destruct(YbXZ input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items key rv ws item kb
D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post & Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Ycb x en z bs tx(YdM x x en bs tx eq_refl(Yja x bs tx))
(Y7O input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yhw(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qah1.

Module QVW.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q5W Q8v QeD Qas Qxq Qcj QT Qb8 QeJ QaK Qcc Qbu QaE Qgx QbQ QaD QaV Qte QpV QaM QQ QbS Qab Q5G Qai QcO QJ Qcn Qac Qag QbPM Qah0 Qah1 QKD Qiv QaG QN QG Qaz Qj3 Qad Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma Yj2D input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->rjbL h ev rec pre ->Yn5 en ev rec ->YaK en ev rec tail ->
Y7 en ->Qb8.Yaw en ev rec ->
(exists stop,Yo mid stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Push.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Yj2x cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _ Push).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Names as[->|[-> ->]].
- exact(YdKP cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Old).
- pose proof(YPA input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2)as Cbk.
exact(YdKO cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old).
Qed.
End TrackCache.
End QVW.

Module QavW.
Import Qv1 QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QyJ QST QR1 QeD Qas Qkg Qcj QT QeJ QaK Qbg Qcc QaE Qgx QbQ QaD QaV Qte QQ QbZ QbS Qab Qai QcO QJ Qcn Qac QVW Qxi QKD QUe Qiv Qaa QaG QmP QN QdY QG Qaz Qj3 Qad Qbl Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma Yj2A input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl(YaY s(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall en mid,
reached Yz s Ybm en ->lower<=clock mid ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
YWx en en bs tx msg fence first ->YaI7 en mid rec ->
(exists stop,Yo mid stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Journal Fields Push.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Yj2D cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros pre v en mid val Prefix(tgt & Path)Data Ret Reach Act Same0 Call End Args Live Between Cs Ga St Stop Len.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(YaxO input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal Fields h Hit Eq pre Prefix Time)as(Tables & Log & Key).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YYh h pre v en ev f0 tgt bs tx msg fence first Kind(path_mapped _ _ _ _ Ms Hit)Fr Ev Path Data Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx msg fence first owns R _ _ _ _).
- rewrite D0;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybu en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:YWx en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ Stop Len).
refine(Ybh7 en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Between _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End QavW.

Module QbZi.
Import QdM.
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
Import QIQ QE0 QRE Qbxd QMx QR1 Qb9 Qas QY QT QaK Qap QaE Qaj QaV QQ Qab Qai QdW Qao QJ Qcn Qac Qag QWP Qiv Qov Qaa QaR QN QdY QG Qj3.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma Ygz0 sys input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz sys ->
reached Yz sys Ybm en ->
Yba start ws ->Step p ->YZ pre bs tx msg fence first X ->
Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YWx pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Step t /\account_snapshot p t bs tx.
Proof.
intros D start U P Sys Main Layout Old Owners Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybji pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(proj2(YeEh pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E
ltac:(rewrite Whole;exact Time)))as Rel.
exact(Yffl cacheTag buf ws X kb input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YD;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)site s args body ls rt
Reach Here Enter outcome t Run Good(proj1(Rel site s args body ls rt Reach Here Enter outcome t Run Good X Owners))).
Qed.
End Prologue.
End TrackCache.
End QbZi.

Module QdG3.
Import Qv1 QdM.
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
Import QIQ QST QMx Qa62 QR1 Qax5 Qas Qj7 Qan QaK QZ Qbg QaE Qaj QaD QbK QQ Qab Qai QJ QaW Qcn Qac Qag Qof QWN QbZi QWO QWC Qiv Qw4 Qsh Qaa QN QdY QG Qj3 Qad.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma Yj2M sys input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz sys ->
reached Yz sys Ybm en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n ws ->
Yba start ws ->Step pre ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->YaI7 en t rec ->
memaddrs t=memaddrs en ->be t=be en ->Step t /\account_snapshot pre t bs tx.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals)Dt Bt.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

assert(Started:Step final /\account_snapshot entry final bs tx).
2:{ destruct Started as(Final & Snap).
assert(LowWord:forall q,w2n q+8<=scratchStart ->memory t q=memory final q).
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
split.
- exact(YzH cacheTag final t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord)))Final).
- refine(Ycb pre entry t bs tx _(Ycb entry final t bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X final t Final
(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord))).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
refine(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre entry hp Prior Ptr0
(eq_trans Di Dom) (eq_trans Bi Byte)_).
intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YgAP cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(YaYJ pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(pinned_frame cacheTag entry p bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YKn cacheTag pre entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(Ygz0 cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial(proj1 Prior)Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YgAo cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Initial)Body Flow TimeP _
(Ygzx cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit A Fr Low Front Before After))).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
destruct(Frame site x args body ls rt Seen Here Enter v y Call Good)as(Pin & Snap).
exact(conj(conj(Move site x args body ls rt Seen Here Enter v y Call Good)Pin)Snap).
Qed.
End Prologue.
End TrackCache.
End QdG3.

Module QaLw.
Import QFc.
Import Qv1 QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QvZ QyJ Qf3 QeD Qas QT QeJ Qan QaK Qa1 Qca Qcc Qgx QbQ Qaj QNK QQ QbS Qab Qkv QlB Qai QJ QfY Qac QgK Qof QavW QdG3 Qje Qi0 Qiv QuO QA1 QaR QN QdY QG Qet Qad QpW Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgzD input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybj(Ya2(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yl y=Yl u ->YZ y bs tx msg fence first owns ->
receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yab x ev ->Y7 a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
Ycx bs tx msg fence first a ev ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop & _ & _ & _ & Ptr & Al & Max & _)
(_ & _ & Before & After & AW & Core & _ & Journal & _)Store Chain N Inv Buf Arena K Target Fields Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM & Links & W1 & W2).
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & Fit & _ & _ & _ & _ & Bs & Ts & _).
pose proof(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)
as(_ & w & old & _ & Work & _ & _ & _ & Cache & _).
pose proof Seed as(_ & item & _ & _ & (_ & Pref) & _).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> & _).
destruct Chain as(E & Cur & Spill).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;destruct Op as[->| ->];[now left|right;now left]).
refine(YeEb cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(Yj2A cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed
(Yej x a ev eq_refl Buf)Arena RM Lay Links W1 W2 Target Journal Fields _).
- intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yo(Yl t)stop);rewrite <-(Fin v R),<-End;exact Ptr.
- intros en mid Reach Cut Body Index Name Keys Opening _ Old.
destruct(evaluate_invariants _ _ _ _ Body)as(Dt & _ & Bt & _).
assert(Base:sourceBase<=w2n YF)by(vm_compute;discriminate).
refine(Yj2M cacheTag en bs pl rows n bo arr tx log buf kb ws X msg fence first a input ctxt s0 k lower en mid rec
D U P Site Reach Before After(proj1 Work)Work Old eq_refl eq_refl eq_refl _
(N.le_trans _ _ _ Base(proj1 Lay))Index Name Keys Opening Dt Bt).
rewrite Body;exact Cut.
Qed.
End TrackCache.
End QaLw.

Module QvV.
Import QFc.
Import Qv1 QdM.
Import QiT.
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
Import Qgj Qo3 BBCopy BBPc Qkh Qho Qas QdI Qau QeJ Qan QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ Qaj Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab Qai QcL QaH QcO Qsl QJ Qac Qag QaL3 QjU QiS Qgd QaJm QavV Qs3 Qmz QaL4 Qje Qi0 QayE QaBb Qvw QaJn QaJo QkL QaLt QayV Qaa QaG QaR QN QG Qay Qaz QcC.
Import QaIX QV4 QqV Quj QvZ QlB QpW Qkv QiD Qte Qot QeD Qlc QuO.
Import QaEk Qur Qamy Qiv QaFp Qlr QoU Qj9.
Import QeX QaLu.
Import QaCr QaLv QaLw Qk8 Qet.

Import Ql0 Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YqW start bs pl rows n bo arr tx log buf msg fence first.
Definition YfaM(Live:state 64 F->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->
YbM(dec_clock x)y j ->Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y.
Definition YcsO(Live:state 64 F->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbM(dec_clock x)y j ->Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->reached driver head Yz a ->List.In(w2n op)Yfi ->Yhu bs pl rows n bo arr tx log buf msg fence first y /\
YqD x y).
End Prefix.

Theorem Ydsr input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YiM head msg owns ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x) ->
YXS start(lower+1) ->
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower+1<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->Live y ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
~Yer a op ->List.In(w2n op)Yfi ->List.In(w2n op)Ynv ->
Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y /\
Yb2k a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start At U P Query Tables LaunchReady x y j Past On Run Next Low W Lx Ly Old Head pc u op a NC Pc Site Fetch Call EndClock No Writer Byte.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(End:Yl y=Yl u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Low;exact Low).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(YlZ start x Ycc(lower+1)M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At
(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query)))as(Selected & Cr & WarmHead & Launches & Quiet & Paid & Create).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_ & _ & Before & _).
refine(Yjqe input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first
(fun z=>Live z /\YgT start head bs pl rows n bo arr tx log buf msg fence first Live z)
(fun z=>Ym4 bs tx msg fence first z /\Yob head bs msg z)
D Launches Quiet Paid Create x y j Past On Run Next ltac:(lia) (conj Lx Head)
(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))) (proj1(proj1 Head))W Old
pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ltac:(lia)_).
intros root stack ev rec tail l ws kb C N X Buf Res _ Fields Key stamp Bundle.
destruct(classic(w2n op=244 \/w2n op=250))as[IsQuiet|OtherLaunch].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
exact(proj1(YgJG stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsQuiet End(proj1(Tables y Ly))
(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
(proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key Bundle)). }
destruct(classic(w2n op=241 \/w2n op=242))as[IsPaid|OtherPaid].
{ pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(Selected head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head))W pc u op AS NC N1 N2
(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch IsPaid ev rec(proj1 X)Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YtR head x bs tx msg fence first ev owns Query(proj1(Tables x Lx))
(YtT head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YgzD stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsPaid End(proj1(Tables y Ly))
(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
(proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(YfS bs tx msg fence first x a ev eq_refl Target)_ Bundle)).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yej x a ev eq_refl Buf)Arena h pre AtH En Prefix Time))). }
assert(CreateByte:w2n op=240 \/w2n op=245)by(clear -Byte OtherLaunch OtherPaid;cbn[Ynv List.In]in Byte;intuition congruence).
pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(YaGn input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next ltac:(lia)
(proj1(proj1 Head))W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch CreateByte Arena ev rec
(proj1 X)Fr Gap(Yej x a ev eq_refl Buf))as Ready.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YtR head x bs tx msg fence first ev owns Query(proj1(Tables x Lx))
(YtT head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YfJQ stamp input ctxt s0 k(lower+1)x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)CreateByte(proj1(Tables x Lx))
(proj2(proj2(proj2 Head))Past Lx a eq_refl)
(proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(YfS bs tx msg fence first x a ev eq_refl Target)Res _ Bundle)).
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(Yn _ _ _ _ _ _ Site Hit)Eq))).
Qed.

Theorem YfQ3 input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->lower<=high ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->w2n YF<=w2n bs ->
YiM head msg owns ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->high+1+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
Yp0 start(lower+1) ->YXS start(lower+1) ->
Yakw head(lower+1)bs tx msg fence first Live ->
YfaM start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YcsO start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Hist On ltac:(lia))as Head.
split;[exact(Rule x y j Past On Run Next Low W Lx Hist Ly Old Head Diff)|].
intros pc u op a NC Pc Site Fetch Call End No Here Writer.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
destruct(YajZ _ head(dec_clock x)y Code Inside Run)
as[Fin|(q & result & Q & LocalSite & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')Code Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as <-.
assert(TimeU:high+1<=clock u)by(rewrite EndClock in Low;exact Low).
destruct(Pass x Past On ltac:(lia)Lx Hist a u op eq_refl Here Fetch No Writer Call ltac:(lia))as(Move & Copy).
destruct(classic(List.In(w2n op)YmA))as[IsLog|NotLog].
{ pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(YlZ start x Ycc(lower+1)M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_ & _ & _ & After & _).
destruct(YeG3 input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D M Site IsLog Fetch eq_refl End ltac:(lia) (proj1(proj1 Head))Old Arena(Copy(or_intror IsLog))After Call Move)as(Ch & LogMotion).
exact(conj Ch LogMotion). }
destruct(classic(w2n op=85 \/ w2n op=255))as[Write|OtherWrite].
{ pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _).
pose proof Old as(Full & Stack & Owned & Order & Store).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
assert(Entry:Yl a=Yl x)by reflexivity.
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yir start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yk0 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Chain))as Storage.
assert(Buffer:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Entry).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime & _ & Before & After & Warm & Core & Links & J & _).
pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[I _];contradiction).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct Write as[IsStore|Destruct].
2:{ pose proof(proj1(proj2(proj2 Light)))as DestructSite.
pose proof(DestructSite head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch Destruct ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Destruct in Fetch.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_ & Child & _).
pose proof Runtime as(hp & _ & _ & _ & Ptr & _).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill))).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain(proj2(proj1 Head))Saved).
- exact(YtR head x bs tx msg fence first ev owns Query(proj1(Tables x Lx))
(YtT head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Chain Missing)). }
pose proof(proj2(Yir start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(YdrX input ctxt s0 k a u ev rec(lower+1)bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch Call ltac:(lia)Layout Child(YfS bs tx msg fence first x a ev Entry Target)
J Cells Before After Ca Nest Xa Ptr Buffer Res(Ysf x a bs tx msg fence first ev Entry Log)
(YD6 x a Entry Order)(YxI x a msg Entry Stack)
(Yz0 x a bs tx msg fence first Entry Owned)Move Storage)as((Xu & _ & Obs) & Post & Motion).
exact(conj(Ybll start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(Ya2I x a u y Entry End Motion)). }
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Writes head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch IsStore ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsStore in Fetch.
destruct(YdbA input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Core Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage)as(Xu & Obs & Keep).
destruct(Yd0i input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage
(YbQQ a u root stack ev rec tail l Nest Xa Obs Keep))as(Post & Motion).
exact(conj(Ybll start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(Ya2I x a u y Entry End Motion)). }
destruct(classic(YabF(w2n op)))as[Byte|OtherByte].
2:{ assert(NotStationary:~YaLc(w2n op)).
{ unfold YabF,YalU in OtherByte;unfold YaLc;cbn[List.In];intuition congruence. }
pose proof(YcuM _ Writer NotStationary NotLog(fun H=>OtherWrite(or_intror H)))as Byte.
destruct(Ydsr input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns Live
D At U P Query Tables LaunchReady x y j Past On Run Next ltac:(lia)W Lx Ly Old Head pc u op NC Pc Site Fetch Call EndClock No Writer Byte)
as(Post & Motion & _);exact(conj Post Motion). }
pose proof(YdZh input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first floor owns Live
D U P Bound Geo Front Query Journal Tables)as Step.
refine(YhaS start head x y a u(lower+1)bs pl rows n bo arr tx log buf msg fence first
(Ybzz start head bs pl rows n bo arr tx log buf msg fence first Live)YabF op Step
Past On ltac:(lia)_ eq_refl End ltac:(lia)Site Fetch Call ltac:(lia)Move Copy Byte(proj1(proj1 Head))Old _).
- exact(conj(conj Lx(conj Head(proj2(proj2(proj2(proj2 Old))))))(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head)))))).
- intros root stack ev rec tail l Nest Chain X Buffer Res Storage Back.
destruct(classic(w2n op=71))as[Self|NotSelf].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Self in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime & _ & Before & After & _ & _ & Links & _).
exact(Yg3S input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Runtime Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
destruct(classic(w2n op=93))as[Is|Not].
2:{ destruct Byte as[[B93|B71]|[Acc|Load84]].
- contradiction.
- contradiction.
- destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_ & _ & _ & After & Warm & Core & _ & J & _).
unfold w2w in Fetch.
exact(Yfmy input ctxt s0 k(lower+1) (w2n op)a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l
D U P Site Acc(fun E=>Copy(or_introl E))Buffer Front Warm Core J After ltac:(lia)Fetch Call Move Nest X Res Storage Back).
- change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Load84 in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_ & _ & Before & After & Warm & _ & Links & J & _).
exact(YdEA input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Warm Buffer J(proj1(proj2 Old)) (proj1(proj2(proj2 Old)))Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Is in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime & _ & Before & After & _ & _ & Links & J & Cap).
refine(YgOQ input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l
D M Site After Links Fetch Call Move Nest X Res Storage Back _).
intros z(regions0 & basecache & lencache & Rtcache & Ocache & Highcache & Apartcache & Cellcache).
destruct(YaJ _ _ _ Nest)as((Frcache & Gapcache & _) & _).
refine(transient_packet_observe input ctxt s0 k a u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first z D Site Fetch Call(proj1 X)Frcache Gapcache Runtime Before After J Cap _).
exists regions0,basecache,lencache;exact(conj Rtcache(conj Ocache(conj(or_intror(conj Highcache Apartcache))Cellcache))).
Qed.

Theorem YbFQ input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->lower<=high ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->w2n YF<=w2n bs ->
YiM head msg owns ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->high+1+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
Yp0 start(lower+1) ->YXS start(lower+1) ->
Yakw head(lower+1)bs tx msg fence first Live ->
YfaM start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->
Ydbp start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(YfQ3 input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns Live D At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(End & Other).
split;[exact(fun C=>proj1(End C))|]. intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
exact(proj1(Other pc u op NC Pc Site Fetch Call EndFrame No Here Writer)).
Qed.
End QvV.

Module QbT9.
Import Qnb QaIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma Qhq QzZ Qax2 QdA Qgw Qia QoU QZ Qdi Qa1 Qbj Qap Qf7 Qcc QaE QbE Qa5 QaQ QbS Qxg Qai Qcf QJ Qje QB7 Qiv QN QG Qbh Qjp QnQ.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition YaDK(s t:T)child top ev rec tail bs pl rows n bo arr tx log buf msg fence first :=
exists ws kb Y,
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y /\
(forall b len,YnT s((child,top)::(ev,rec)::tail)b len ->Y b len) /\
(forall b len,YcJ t ev b len ->Y b len).

Lemma YkbF(start s t:T)child top ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first:
YaK s child top((ev,rec)::tail) ->
nested_frames root stack((child,top)::(ev,rec)::tail) ->
Yt4 start s ->Ya0 t ev rec ->YdV s t ev rec ->
YaDK s t child top ev rec tail bs pl rows n bo arr tx log buf msg fence first ->
Yhu bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros Current Nested Head(Et & Ct & _)Obs(ws & kb & Y & Bundle & Old & Parent).
destruct(proj2 Head _ _ _ Current)as((_ & _ & (_ & All & _) & _) & _).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest & Eq);injection Eq as <- <- <-;exact Rest. }
assert(Full:YxP s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _ C
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,YaK t e q rest ->e=ev /\q=rec /\rest=tail).
{ intros e q rest(E & R & Chain).
unfold YD in Et,E;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len).
{ intros p r I;destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(YZX s t ev p r High Fr Above(Full p r I)). }
intros e q rest Next.
destruct(Only _ _ _ Next)as(-> & -> & ->).
apply(Ydbs t bs pl rows n bo arr tx log buf msg fence first _ ws kb Y(proj1(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb Y cacheTag t Bundle))).
intros p r[Pair|I]b len Item.
- injection Pair as <- <-;exact(Parent b len Item).
- apply Old;exists p,r;split;[right;now right|exact(Back p r I b len Item)].
Qed.

End TrackCache.
Import Parameters SourceSemantics.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YkbG input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first(x y:T)j(Extra:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->YbL start x ->YbM(dec_clock x)y j ->
Yt4 start x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
Extra /\ exists cacheTag ws0,YaA x ws0(fst cacheTag) /\ YaDK cacheTag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first) ->
Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y /\ Extra.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(YaLy input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:YdV x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ylf _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above & Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaJ _ _ _ Sub)as((_ & Gap & _) & _).
assert(St:Ya0 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(More & tag & w & AtX & Post).
split;[exact(YkbF tag start x y child rec parent prev rest _ _ bs pl rows n bo arr tx log buf msg fence first C N Full St Obs Post)|].
split;[|exact More].
destruct Post as(ws1 & kb & Y & Bundle & _).
pose proof(proj2(Y4H bs pl rows n bo arr tx log buf msg fence first ws1 kb Y tag y Bundle))as AtY.
intros hp ws item next Top0 Initial0 Final0.
destruct(live_cache_unique x w(fst tag)ws item AtX Initial0)as(_ & Eq).
destruct(live_cache_unique y ws1(fst tag)ws next AtY Final0)as(_ & Eq2).
subst item next;intros base len Min Size Bound Clear;exact Clear.
Qed.
End QbT9.

Module Qc7e.
Import QY.
Import QZ.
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
Import Qb9 QL4 QA6 Qaij QmL Qcj QFK QT QU QsA Qap Qf7 QQ Qqk Qbf9 QaH QwM Qbp3 QafS QjA QmP QaR QN Qaq Qay Qad QAo.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Import ListNotations.


Import QgW QZ QdM QaqX QdL QakC QaG QaO.

Lemma YfFg {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:
YFq s bs tx msg fence first hp old fresh warm owns ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Group & _)D B Keep.
refine(Y1i s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;left;unfold YA.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r(old++fresh))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|].
intros b len a Seg Cell;apply Keep;do 3 right;exists r,b,len;auto.
Qed.

Lemma YhYA {F}(s t:state 64 F)child bs tx msg fence first bound account storage(owns:word 64->N->Prop):
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
YZ s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(Yht,s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Ch Fr Access Links Rt Bs Tx Msg Call.
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Debit).

destruct(YagV en last bs tx msg fence first owns child bound account storage ret k M Name Fr
(Yh5 s en bound child account storage eq_refl Access)Links
(Yiz s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
Bs Tx Msg Body Debit)as(_ & _ & _ & _ & hp & o & f & Layout & Cold).
refine(Ycb s en(set_locals(locals s)last)bs tx(YdM s s en bs tx eq_refl(Yja s bs tx))_).
exact(YfFg en(set_locals(locals s)last)bs tx msg fence first hp o f[account;storage]owns Layout D Byte Cold).
Qed.
End Qc7e.

Module QdG4.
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
Import QdL Qo7 QME QaR QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

 
Definition YewK(owns:word 64->N->Prop) (h top b:word 64)len :=
owns b len \/ (w2n h<=w2n b /\24<=len /\w2n b+len<=w2n top).

Lemma Yjn0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first(YewK owns h top).
Proof.
intros Grow(H & _ & _ & _ & _ & _ & _ & Room & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold Yo in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(YuV s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len[I|(Low & Size & End)].
- specialize(Bounds' b len I);lia.
- split;[lia|auto]. }
split;[|exact(proj2 Gt)];intros item I;split;[exact(proj1(proj1 Gt item I))|].
intros b len c k[Old|(Floor & _)]Seg.
- exact(proj2(proj1 Group' item I)b len c k Old Seg).
- right;pose proof(proj2(proj2(YHH s h item c k(proj1(proj1 Group item I))Seg)));lia.
Qed.
End QdG4.

Module QdG5.
Import QaA Qc7e QdM.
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
Import QvN QbTA Qb3x Q9E Qbpz Qas QY Qa2 QU Qm5 QzN Qqa QoU Qap Qf7 Qm4 QaD Qj8 QdL QQ QTV QqV QdG4 Qo7 Qiv QeX Qbf QN Qaq QaxV Qad.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi evaluate.
Import ListNotations.

Theorem Ylqs {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
w2n log+YH<=w2n tx ->
(forall b len,YcJ s parent b len ->X b len) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
evaluate(Yc0,s)=(None,t) ->
account_snapshot s t bs tx /\exists hp top,Yo s hp /\Yo t top /\
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb(YewK X hp top).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Parent
(RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Saved & Pin)E.
assert(ItemAway:Yat(YcJ s parent)item).
{ intros b len c k A Seg;exact(High b len(Parent b len A)c k Seg). }
assert(RowAway:forall q,List.In q L ->Yat(YcJ s parent)q).
{ intros q I b len c k A Seg;exact(Saved q I b len c k(or_introl(Parent b len A))Seg). }
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
pose proof(Yaxx s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(YabK s t hp M H A Max E)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbD k _(Ybw k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yat(YcJ s parent)r ->
forall b len a,YV r b len ->YA b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YA in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YS in Clear;lia. }
pose proof(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK)as Post.
split.
{ refine(YfFg s t bs tx msg fence first hp old fresh warm
(YR bs pl rows n bo arr tx log builder fence first)Lay Dom Byte _).
intros a Case;apply LK;destruct Case as[C|[C|[C|(q & b & len & I & Seg & Cell)]]].
- now left.
- right;now left.
- right;right;now left.
- do 3 right;exists q,b,len;split;[apply in_or_app;auto|auto]. }
exists hp,top;refine(conj H(conj Pt(conj _ _))).
{ exact(Yjn0 s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm X(proj1 Span)Lay Post RT). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj _(conj _ _))))).
3:{ intros b len[I|(Low & _)]c k Seg;[exact(High b len I c k Seg)|].
destruct Cache as(h & H0 & _ & _ & Base & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
right;exact(N.le_trans _ _ _(proj2(proj2(Ykw s hp ws item Base C0 c k(or_intror Seg))))Low). }
4:{ split;[|exact Pin]. intros q I b len c k[[Old|(Low & _)]|Region]Seg.
- exact(Saved q I b len c k(or_introl Old)Seg).
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first L q Ext I hp old fresh warm Lay))as R.
right;exact(N.le_trans _ _ _(proj2(proj2(YHH s hp q c k R Seg)))Low).
- exact(Saved q I b len c k(or_intror Region)Seg). }
{ apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia. }
2:{ refine(Yd0y s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
+ apply Early;unfold YA in B;lia.
+ apply Early;unfold YA in T;lia.
+ apply LK;right;right;now left.
+ apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(Ycu s hp _ _ _ _ Rep Base Wide b len S)))).
+ apply Early;unfold YA in J;lia. }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yh4 s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YA in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(Ykw s hp ws item Low C0 b len(or_intror Seg))))).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact Post.
Qed.

Theorem Ylqu(s t:state 64 HostMemory.HostMemory)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
w2n log+YH<=w2n tx ->
Yal3 s parent ->
(forall b len,YcJ s parent b len ->X b len) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
evaluate(Yc0,s)=(None,t) ->
account_snapshot s t bs tx /\exists Y,Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y /\
(forall b len,X b len ->Y b len) /\
(forall b len,YcJ t parent b len ->Y b len).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Big Parent Start Run.
destruct(Ylqs s t child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X
M Fr Above Ch Ix Chain Pk Logs Floor After Parent Start Run)as(Snap & hp & top & Ptr & Stop & Next).
split;[exact Snap|].
exists(YewK X hp top);split;[exact Next|split;[intros;now left|]].
pose proof(proj1 Start)as(h & _ & _ & _ & H & Al & Max & _).
pose proof(Yc7 s hp h Ptr H)as Eq;subst h.
destruct(Ye1d s t parent previous hp child M Fr Above(proj1(proj1 Ix))Ch Ptr Max Al Pk Run)
as(Extent & Del & l & Pre & Post & Vec).
intros b len[I|(v & cap & Slot & Data & Size & Small & Low & ->)].
- destruct(Del b len I)as[Old|New].
+ left;apply Parent;now left.
+ right;exact(conj New(Extent top Stop b len I)).
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec top Stop b cap Data Size Small)as[(D & C)|(AboveHp & End & _ & [Min|One])].
+ left;apply Parent;right;exists l,cap;auto 8.
+ right;split;[exact AboveHp|split;[lia|exact End]].
+ destruct Pk as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d0 & count & cap0 & Slot0 & (Data0 & _) & _) & _).
rewrite Pre in Slot0;injection Slot0 as <-;exfalso;exact(Big l d0 Pre Data0 One).
Qed.
End TrackCache.
End QdG5.

Module Qc7f.
Import QdM.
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
Import QGm Qas QU Qm5 QoU Qap Qf7 Qcc Qm4 QaD QQd QQ QqV QbT9 QdG5 QbuI QGU QB7 Qiv QeX QN.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem Ykbs(s u z:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb:
let builder:=BuilderKeyBuffer buf in
let X:=YnT s((child,top)::(parent,prev)::rest)in
YaK s child top((parent,prev)::rest) ->
YrE s msg ->YtQ s ->
YG parent ->w2n child+280<=w2n parent ->
Ycp u parent prev ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yc0,u)=(None,z) ->
YadR s u parent ->w2n log+YH<=w2n tx ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot u z bs tx /\YaDK cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Full M Ch I Run Prefix After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YaQj s u parent Prefix)as(Back & Headers).
assert(Big:Yal3 u parent).
{ intros l data Slot Data One.
destruct(Headers l data 1 Slot Data One)as(Old & Base & Cap).
exact(proj1(proj1(proj2(Order child top _ C)))l data Old Base Cap). }
assert(Both:forall b len,YcJ u parent b len ->X b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|
exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycn u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as <- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:Yjs u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Low.
assert(A:YcJ u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists X;auto]. }
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Limit.
destruct(Yad8 u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)
as(Logs & Base).
destruct(Ylqu cacheTag u z child parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X
M Fr Gap Ch I Chain Full Logs Base After Big(fun b len A=>proj1(Both b len A))Seed Run)as(Snap & Post).
split;[exact Snap|exists ws,kb;exact Post].
Qed.

Lemma YkbH(s z t:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:
YaDK cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YadR z t parent ->
(forall ws kb Y,Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb Y ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y) ->
YaDK cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(ws & kb & Y & Bundle & Old & New)Headers Pass.
exists ws,kb,Y;split;[now apply Pass|split;[exact Old|]].
intros b len A;exact(New b len(proj1(YaQj z t parent Headers)b len A)).
Qed.
End TrackCache.
End Qc7f.

Module QclV.
Import QdM Qv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q3j QvN QaGY Qas QL4 Qh8 Qah Qap Qf7 QaD QQ Qcf Qac Qof Qbr7 Qc7f QbT9 QbdF QbuI Qiv Qov QmP QN QdO.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition storage_keys:=Yxv++[strlit "ws";strlit "journal_n";strlit "journal";strlit "journal_cap"].

Lemma Yfa4(s t:S)stmt r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(stmt,s)=(r,t) ->
(forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Run Keys Low(RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Tables:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k I;apply Keys;apply in_or_app;left;cbn in I|-*;tauto).
split.
{ refine(Yiz s t _ _ _ _ _ _ RT D B _ Low).
intros k I;apply Keys;apply in_or_app;now left. }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(YgX s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply Low;lia.
- refine(Yxj ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s t Tables _ D B Low Prefix).
apply Keys;apply in_or_app;right;now left.
- refine(YaZC bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yss tx cacheTag)L Before After s t stmt r Rows Run Tables _ Low).
intros k I;apply Keys;apply in_or_app;right;now right.
Qed.

Lemma YkbJ(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped z ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YcvW z y ev rec M Fr Lo Room St Exit)as(_ & _ & Kept & _).
destruct Exit as[Eq|(h & u & H & Run & Y)].
- exact(pinned_frame cacheTag z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Eq Seed).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
apply(pinned_frame cacheTag u y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Y).
refine(Yfa4 h u Ywz None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Run _ _
(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)).
+ intros k I;set(allow:=fun f=>bool_decide(f=strlit "frame_exception") || bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ywz,h)(proj1 Mh)_ _ _ Run);
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];vm_compute;reflexivity.
+ intros a End;rewrite <-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.

Lemma YkbK(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped z ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QdM.account_snapshot z y bs tx.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YcvW z y ev rec M Fr Lo Room St Exit)as(_ & _ & Kept & _).
destruct Exit as[Eq|(h & u & H & Run & Y)].
- exact(YdM z z y bs tx Eq(Yja z bs tx)).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(YdM z u y bs tx Y
(Ycb z h u bs tx(YdM z z h bs tx H(Yja z bs tx))
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X h u
(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)D Byte _))).
intros a End;rewrite <-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.

Lemma YkMg(x z y:S)child top ev rec rest bs pl rows n bo arr tx log buf msg fence first:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped z ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
Ycp z ev rec ->
YaDK cacheTag x z child top ev rec rest bs pl rows n bo arr tx log buf msg fence first ->
YaDK cacheTag x y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros B L M Fr Lo Room St Exit Full Resume.
refine(YkbH cacheTag x z y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first Resume _ _).
- destruct Resume as(ws & kb & Y & (Rt & _) & _).
destruct Rt as(hp & _ & _ & _ & Ptr & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
pose proof(YboQ z y ev rec Fr Lo Room(YcvW z y ev rec M Fr Lo Room St Exit))as(_ & _ & Keep & _).
apply(Ya6X z y ev rec Full).
intros a A;apply Keep.
destruct(YxU z ev rec hp a(Yev z ev rec Full)Fr Ptr A)as[H|H];[left;lia|now right].
- intros ws kb Y;exact(YkbJ z y ev rec _ _ _ _ _ _ _ _ _ _ _ _ ws kb Y B L M Fr Lo Room St Exit).
Qed.
End TrackCache.
End QclV.

Module QbDY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD QrK.
Import QalQ QuV QaR Qbm QaNl.
Import QasL Qr3 QakC Qi4 QdL Qa9 Qbb Qa4 Qbf QaA.

 
Theorem Yc6Y {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YHF x y log ->
w2n bs+80<dimword 64 /\
exists hp old,List.Forall2(YaP x bs)(block_rows++[YaC])old /\
Yb0(fun b len=>b=bs /\len=80)x y /\
forall q,List.In q old ->Ybb x hp q /\Yb0(YV q)x y.
Proof.
intros(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv)Pass.
pose proof Lay as(H & Al & Lim & BsTx & _ & _ & _ & _ & _ & _ & Bl & Bind & _ & _ & ND & Bounds).
destruct(Ext hp old fresh warm Lay)as(Group & Diff).
set(allrows:=inners++fresh).
destruct(Yc8y(fun _=>True)allrows)as(items & Unique & Sub & Cover).
assert(Journal:forall i tab,w2n i<w2n count ->Yj x(YgA log i)0=Word tab ->
List.In tab(map Yv items)).
{ intros i tab Lt T;apply Cover;[exact I|].
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->
exists r,Yv r=tab /\List.In r allrows).
{ intros off Io S;destruct(YUJ off Io)as(spec & Tin & _ & Eq);subst off.
destruct(Ybg x tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sq) & _)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+ apply(SlotMember 32);[cbn;auto|congruence].
+ destruct(Cv tab Reg)as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
assert(Inside:forall r,List.In r items ->List.In r(inners++(old++fresh)++warm)).
{ intros r Ir;destruct(Sub r Ir)as(J & _);apply in_app_or in J as[J|J];apply in_or_app;[now left|right].
apply in_or_app;left;apply in_or_app;now right. }
assert(Protect:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall r,List.In r items ->forall c k,YV r c k ->YS b len c k) ->
forall a,YA b len a ->memory y a=memory x a).
{ intros b len Low Size End Away.
assert(Fit:forall h,Yo x h ->w2n b+len<=w2n h).
{ intros h P;unfold Yo in H,P;rewrite H in P;now injection P as <-. }
refine(proj2(Pass b len(fun _=>False)Low Size Fit _)).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj Unique(conj Journal _))))))).
- split.
+ intros r Ir;destruct(proj1 Group r(Inside r Ir))as(R & Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
* exact(Away r Ir c k Seg).
* apply(Apart log YH c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(Inside r Ir)(Inside q Iq)).
- intros t Bad;contradiction. }
assert(Bs:YR bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;split;reflexivity).
split;[pose proof(w2n_lt tx);lia|].
exists hp,old;split;[exact Bl|split].
- intros b len a(-> & ->)C;destruct(Bounds bs 80 Bs)as(L & K & E).
exact(Protect bs 80 L K E(fun r Ir c k S=>proj2(proj1 Group r(Inside r Ir))bs 80 c k Bs S)a C).
- intros q Iq.
assert(J:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(Q:List.In q(inners++(old++fresh)++warm))by(apply in_or_app;now right).
pose proof(proj1(proj1 Group q Q))as Ready;split;[exact Ready|].
intros b len a Seg C;destruct Ready as(L & _ & Wide & Live).
destruct(Ycu x hp _ _ _ _ Live L Wide b len Seg)as(B & K & E).
refine(Protect b len B K E _ a C).
intros r Ir c k S;refine(proj2 Group r q(Inside r Ir)Q _ b len c k Seg S).
destruct(Sub r Ir)as(Ir0 & _);apply in_app_or in Ir0 as[I0|I0];[exact(Diff r q I0 J)|].
rewrite <-List.app_assoc in ND;intros Eq.
apply(YaGM old _ q r ND Iq(in_or_app _ _ _(or_introl I0)));now symmetry.
Qed.

Import QaqX QdM Qi0 Qoc QqQ Qac QZ Qas QN.

Lemma YkTU {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->YHF x ep log ->
evaluate(YoH,ep)=(None,fin) ->Yl t=Yl fin ->
account_snapshot x t bs tx.
Proof.
intros(_ & _ & _ & address & lo & prior & _ & R & _)Epi Pass Root End.
destruct(Yc6Y x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior R Pass)
as(Fit & hp & old & Rows & Block & Keep).
destruct(evaluate_invariants _ _ _ _ Epi)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Root)as(D1 & _ & B1 & _).
refine(YdM x fin t bs tx End _).
refine(Y1i x fin bs tx hp old(eq_trans D1 D)(eq_trans B1 B)Rows _ _).
- intros i Bound;unfold Yj;rewrite(YMG ep fin Root).
apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YA;rewrite Yq by lia;lia.
- intros q I;destruct(Keep q I)as(Q & Same);split;[exact Q|].
intros b len a Seg C;rewrite(YMG ep fin Root);exact(Same b len a Seg C).
Qed.
End QbDY.

Module QbUa.
Import QZ QbDY QaqX QdM.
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

Import QaA QgD QlV QvN Qbdt Qas QY Qep Qah QdI QQO QuV QaKA Qr3 QaD Qj8 QQ Qac QbW Qof Qabi Qiv Qi8 QaG QN Qaq Qmd QaO Qad QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi.

Lemma YgUy {F}(x y:state 64 F):
mapped x ->witer journal_guard journal_body x y ->
be y=be x /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws").
Proof.
intros M Run;enough(mapped y /\be y=be x /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))by tauto.
induction Run as[|w wv r u Wi(Mw & Byte & Name)Guard Nz Tick B Rr];[auto|].
split;[exact(YP _ _ _ _ B Mw)|split].
- destruct(evaluate_invariants _ _ _ _ B)as(_ & _ & E & _);exact(eq_trans E Byte).
- refine(eq_trans _ Name).
exact(Yao _ _(proj1 decoder_keeps_ws) (journal_body,dec_clock w)(proj1 Mw)ltac:(vm_compute;reflexivity)_ _ B).
Qed.

Theorem YkLt {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
witer journal_guard journal_body x y ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run(Rx0 & item & address & L & (Placed & C) & Gaps & Loc & High & (prior & (rn & State) & Floor) & Saved & Pin).
pose(builder:=BuilderKeyBuffer buf).
pose(lo:=Yss tx cacheTag).
pose proof Bounds as(Before & Aft & Bo & Arr & _).
assert(After:w2n log+YH<=w2n tx)by lia.
pose proof State as(N & Cap & Dir & Hist & Rm & O & Ext0 & Cv0).
pose proof Rm as(h0 & os0 & fs0 & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds0).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id0 & (_ & (_ & SlotO) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id0;exact SlotO. }
destruct(YJ2 x y bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))Run)
as(_ & _ & (_ & _ & Dom & Mono) & Preserve & Pass).
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
split.
2:{ destruct(Yc6Y x y bs pl rows n bo arr tx log address builder msg fence first prior Rx Pass)
as(Fit & heap & tabrows & Bl & Block & Keep).
refine(Y1i x y bs tx heap tabrows Dom(proj1(YgUy x y M Run))Bl _ Keep).
intros i Bound;unfold Yj;apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YA;rewrite Yq by lia;lia. }
assert(Reg:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Bounds0 _ _ Reg))as Low.
pose proof(Yak2 x y tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Reg Before After Rm O Ext0 Cv0 Run)as Ry.
destruct(Yb8C y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' & Rows & Only).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YR bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early /\len=span) \/YnD ws item b len ->
(forall a,YA b len a ->memory y a=memory x a) /\
(forall top r,Yo y top ->Ybb y top r ->YfM prior(Yv r) ->
forall c k,YV r c k ->YS b len c k)).
{ intros b len Choice.
refine(Ya8j x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct Choice as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(Ya6 x h top q r Q Ready A);subst q.
destruct Choice as[(-> & ->)|[(-> & ->)|S]].
+ exact(Away _ _ _ _ E Seg).
+ pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YS,early,span in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+ exact(Saved r I b len c k(or_intror(or_intror S))Seg). }
assert(New:YaA y ws item).
{ pose proof Ry as(_ & _ & _ & _ & _ & _ & (stop & os & fs & wm & Ptr & Align & Bound & _) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(YgUy x y M Run)as(Byte & Name).
refine(Yh4 x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact Name.
+ intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split;[exact(Preserve X Rx0)|].
exists item,address,L';refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Rows _))))).
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YNO y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- split;[|exact Pin]. intros r I b len c k Region Seg.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
destruct Region as[Old|S].
+ refine(proj2(Ya8j x y bs pl rows n bo arr tx log address builder msg fence first prior X b len Rx Rx0 Old Pass _)
top r(proj1 Layout)Ready(Only r I)c k Seg).
intros h1 q Ptr Rq Registered d size Cell.
destruct(Cv _ Registered)as(other & J & Eq).
pose proof(proj1(Each other(in_or_app _ _ _(or_introl J))))as Qo.
assert(other=q)by exact(Ya6 x h h1 other q Qo Rq Eq);subst other.
exact(Saved q J b len d size(or_introl Old)Cell).
+ exact(proj2(Replay b len(or_intror S))top r(proj1 Layout)Ready(Only r I)c k Seg).
Qed.

Theorem YdRF(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
(exists e w,Yl e=Yl x /\witer journal_guard journal_body e w /\Yl y=Yl w) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot x y bs tx.
Proof.
intros M Links Bounds(e & w & Fe & W & Fw)Seed.
pose proof Bounds as(B & L & A & T & _).
assert(After:w2n log+YH<=w2n tx)by lia.
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YkLt e w bs pl rows n bo arr tx log buf msg fence first floor ws kb X
Me(Yb8 x e Fe Links)Bounds W
(pinned_frame cacheTag x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fe Seed))as(Pin & Snap).
exact(conj(pinned_frame cacheTag w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fw Pin)
(YdM x w y bs tx Fw(Ycb x e w bs tx
(YdM x x e bs tx Fe(Yja x bs tx))Snap))).
Qed.

Theorem YkHH(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
(exists e w,Yl e=Yl x /\witer journal_guard journal_body e w /\Yl y=Yl w) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Route Seed.
exact(proj1(YdRF x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Route Seed)).
Qed.

Theorem YdtW(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run Seed.
pose proof Bounds as(B & L & A & T & _).
assert(After:w2n log+YH<=w2n tx)by lia.
destruct(Y7I x y(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- split;[|exact(YdM x x y bs tx Fr(Yja x bs tx))]. exact(pinned_frame cacheTag x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fr Seed).
- exact(YdRF x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X
M Links Bounds(ex_intro _ e(ex_intro _ w(conj Fe(conj W Fw))))Seed).
Qed.
Theorem YiCP(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Run Seed.
exact(proj1(YdtW x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Seed)).
Qed.
End TrackCache.
End QbUa.

Module Qccy.
Import Qnb.
Import QdM.
Import Qiv.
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
Import QgD Qhq Qa5K QdA Qh8 QlI Qep QdI QR6 Qgw Qcz Qjy Qdu QiV Qdi Qa1 Qbj Qap Qf7 Qcc QaE Qaj Qc6 QaD QaZ QbE Qa5 QQ QaQ QbS Qcy Qab Qai QaH Qcf QJ Qcn Qac Qof QjU QiS QclV QbUa QbT9 Qvb QvV Qje QB7 Qiv Qaa QN QG Qay Qbh QnQ QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YfYw(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
forall mid ep en result z,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached YU(dec_clock x)Qcz.finish_body en ->Yl en=Yl ep ->
mapped en ->evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
forall ws kb,Yba start ws ->FLOOKUP(globals x)Yd2=Some(ValWord kb) ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(YnT x((child,rec)::(parent,prev)::rest)) ->
account_snapshot en z bs tx /\Ycp z parent prev /\YaDK cacheTag x z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.

End TrackCache.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Definition YgEd(x y:T)bs pl rows n bo arr tx log buf msg fence first:=
account_snapshot x y bs tx /\exists ws kb X,YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X /\
forall tag,Yds tag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists w k Y,Yds tag y bs pl rows n bo arr tx log buf msg fence first w k Y.

Theorem YkbE input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor(x y:T)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->YbL start x ->YbM(dec_clock x)y j ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
Yau x ->YbH bs tx log bo arr floor ->
(forall cacheTag,YfYw cacheTag start x y bs pl rows n bo arr tx log buf msg fence first) ->
Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y /\
YgEd x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Layout Release P Res HeadSite Pre On Run Next Low Bank Step Inv Links Geo Body.
refine(YkbG input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first x y j _
D Layout Release P Res HeadSite Pre On Run Next Low Bank Step(proj1 Inv)_).
intros child rec parent prev rest Chain Fr Gap St Obs.
pose proof(Yn _ _ _ _ _ _ HeadSite(Ycf head x Pre))as Site.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Geo as(B & L & Bo & Arr & _).
assert(After:w2n log+YH<=w2n tx)by lia.
destruct(YdME input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D Site Chain ltac:(lia)Inv)as(ws & kb & Work & Key & OldSeed).
enough(Keep:forall tag,Yds tag x bs pl rows n bo arr tx log buf msg fence first ws kb(YnT x((child,rec)::(parent,prev)::rest)) ->
account_snapshot x y bs tx /\YaDK tag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ split.
- destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb(YnT x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag0 & Pin0).
split;[exact(proj1(Keep tag0 Pin0))|].
exists ws,kb,(YnT x((child,rec)::(parent,prev)::rest));split;[exact OldSeed|].
intros tag Pin;destruct(Keep tag Pin)as(_ & w & k0 & Y & New & _);exists w,k0,Y;exact New.
- destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb(YnT x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag & Pin).
exists tag,ws;exact(conj(proj2(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb _ tag x Pin))(proj2(Keep tag Pin))). }
intros cacheTag Seed.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & RecX & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite RecX in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:Yoc y)by(destruct(YeF y Next)as(w & G & Pos & _);exists w;split;assumption).
destruct(YaqA(dec_clock x)y j(proj1 M)Run Act Step)
as(mid & ep & en & At & Mid & Sel & Call & Route & Edge & Visit & End & Raw).
assert(Actual:exists result z,evaluate(Qcz.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z /\
(Yl y=Yl z \/exists h u,Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl y=Yl u)).
{ destruct Raw as[(rv & z & E0 & Eq & Time)|(exn & z & E0 & (h & u & _ & H & _ & Catch & U) & Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result & z & BodyRun & Flow & Time & Exit).
pose proof(proj1(Ylf _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaJ _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaJ _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Mz:mapped z)by exact(YP _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h & u & H & Catch & U)].
- rewrite <-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya0 u parent prev)by(change(Ya0(Yl u)parent prev);now rewrite <-U).
rewrite <-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YboP h u parent prev Mh Fr Room Su Catch))). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
pose proof(pinned_frame cacheTag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(YdtW cacheTag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _
Mm(Yb8 x mid Mid Links)Geo Call S1)as(S2 & PreSnap).
pose proof(pinned_frame cacheTag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
destruct(Body cacheTag child rec parent prev rest Chain Fr Gap ltac:(lia)Room St Obs mid ep en result z
At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws kb Work Key S3)as(Snap & Packet & Resume).
split.
{ destruct Resume as(w & k0 & Y & Post & _).
refine(Ycb x mid y bs tx(YdM x x mid bs tx Mid(Yja x bs tx))_).
refine(Ycb mid en y bs tx(YdM mid ep en bs tx End PreSnap)_).
exact(Ycb en z y bs tx Snap
(YkbK cacheTag z y parent prev bs pl rows n bo arr tx log buf msg fence first w k0 Y
B After Mz Fr ltac:(lia)Room St Exit Post)). }
exact(YkMg cacheTag x z y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first
B After Mz Fr ltac:(lia)Room St Exit Packet Resume).
Qed.
End Qccy.

Module QdG6.
Import QdM Qv1.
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
Import QgD QaFi Q2r Qpa QT QU QOw QdI Q7q QAU QTF Qv2 Qap QaE Qoj QaD Qj8 QQ Qac Qabi QbUa QaPu Qiv Qw4 Qi8 QN QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YkH1(h u:T)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped h ->Yau h ->YbH bs tx log bo arr floor ->
(exists e w,Yl e=Yl h /\witer journal_guard journal_body e w /\Yl u=Yl w) ->
Yds cacheTag h bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YjD h u.
Proof.
intros M Links Bounds(e & w & E & Run & W) (_ & item & address & L & _ & _ & _ & _ & (prior & (rn & State) & _) & _).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite E).
destruct(YJ2 e w bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 h e E Links)Bounds
(Y6v h e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))Run)
as(_ & _ & Prot & _).
exact(Yn3 h e u(Ymc h e E)(Yn3 e w u Prot(Ymc w u W))).
Qed.

Theorem YhXy(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped s ->YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yau s ->YbH bs tx log bo arr floor ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot s t bs tx.
Proof.
intros M Fr Act Empty Links Bounds Pre Run Caught Err Handler End Seed.
pose proof Bounds as(BL & Lo & Bo & Arr & _).
assert(LT:w2n log+YH<=w2n tx)by lia.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof Fee as(G & D0 & Byte & _).
pose proof(YzH cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT
(conj G(conj D0(conj Byte(Y6p _ _ _ Fr Fee))))Seed)as Sh.
destruct(Yahl s h child bs tx msg fence first X Fr Fee(proj1 Seed))as(_ & _ & Lh & _).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).

pose proof(Yarn h u Mh Restore)as Path.
pose proof(YkH1 h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as High.
destruct(YdRF cacheTag h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as(Su & Snap).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }

destruct Change as(Gl & Dom & Order & Words).
split.
2:{ exact(Ycb s h t bs tx
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s h Seed D0 Byte(Y6p _ _ _ Fr Fee))
(Ycb h u t bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X u t Su Dom Order
(Y6p _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))). }
refine(YzH cacheTag u t bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT _ Su).
exact(conj Gl(conj Dom(conj Order(Y6p _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))).
Qed.


End TrackCache.
End QdG6.

Module QcwI.
Import QdM Qv1.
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
Import QlV QvN Qb9 QaTh QCE Qas QY Qah QuS Qap Qf7 QaD QQ Qdc Qqk Qcf Qcwm Qcci QafS QbuI Qiv QxF QaS5 QN Qaq Qai0 Qad.
Import Qae.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Definition YkLO:=Eval vm_compute in call_closure 5000[] (map strlit["set_retdata";"stack_push";"address_to_u256"]).
Local Definition YkLK f:=existsb(fun g=>bool_decide(g=f))YkLO.

Lemma YkLR(s t:T)p r:
(p=Yy8 \/p=YtA \/p=YHC) ->mapped s ->evaluate(p,s)=(r,t) ->
forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yao k YkLK _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.

Lemma Yee0(s t:T)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycp s ev rec ->be t=be s ->
(forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YQR s s t ev[] /\forall bs tx msg fence first,Yb1 s t bs tx msg fence first) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ycp t ev rec /\YadR s t ev /\
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot s t bs tx.
Proof.
intros BL LT Full Byte Keys Effects Seed.
pose proof Seed as(Rt & item & address & L & (Placed & C) & Gaps & Loc & High & Rows & Saved).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
destruct(Effects hp H Lim)as(Keep & (Dom & Mono & Words & _) & Pass).
split;[exact(YmX s t ev rec Full Dom Mono Words)|].
split;[exact(Ya6X s t ev rec Full Words)|].
split;[|exact(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s t hp Seed H Dom Byte(fun a _=>Keep a))].
split;[exact(Pass bs tx msg fence first X Rt)|].
pose proof(Pass bs tx msg fence first X Rt)as(stop & _ & _ & _ & Ptr & Align & Bound & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(h & P & Grow & _).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
pose(builder:=BuilderKeyBuffer buf).
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- refine(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
pose proof Rt as(h0 & _ & _ & _ & H0 & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H0;rewrite H in H0;injection H0 as <-;intros;apply Keep;lia.
- refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))
(Pass bs tx msg fence first _(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first C))).
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yh4 s t hp stop ws item Cache Grow(Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Part W;apply Keep.
pose proof(Ykw s hp ws item Base Cache b len Part);unfold YA in W;lia.
- refine(Yv0 s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)L Rows _ _ BL LT).
+ constructor;[exact H|exact Ptr|exact Align|exact(conj Grow Bound)|apply Keys;right;now left|apply Keys;do 2 right;now left|exact Dom|exact Byte|exact Keep].
+ intros k I;apply Keys;do 3 right;exact I.
Qed.

Lemma YgEg(s t:T)p ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(p=Yy8 \/p=YtA \/p=YHC) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
Yj s ev 216=panSem.Word(n2w 0) ->
Yh3 s ev ->YER s ev rec ->Ycp s ev rec ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ycp t ev rec /\YadR s t ev /\
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot s t bs tx.
Proof.
intros BL LT Which M Fr Lo Room St Zero Fit Log Full Run Flow.
apply(Yee0 s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Full
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) (YkLR s t p r Which M Run)).
intros hp H Lim.
{ destruct Which as[->|[->| ->]].
- exact(Ybv6 s s t Yy8 ev rec[]r hp(or_introl eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full
ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(Ybv6 s s t YtA ev rec[]r hp(or_intror eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full
ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(Yc1Y s s t ev rec[]r hp M Fr St H Lim Fit Log Full
ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow). }

Qed.
End TrackCache.
End QcwI.

Module QdG7.
Import Qc7e QdM Qv1.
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
Import QlV QvN Qb9 QcJb QfR Qas QmL Qcj QU Qap QaD QQ Qqk QaH QclV Qbr8 Qiv QN Qaq Qay QAo.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem YkS9(x y:T)child bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped x ->Ya x(strlit "child")child ->YG child ->
Ypb x child ->Ybf x child msg ->
evaluate(Yht,x)=(None,y) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot x y bs tx.
Proof.
intros BL LT M Ch Fr Ready Links Call Seed.
destruct Ready as[(A & B)|(bound & account & storage & Access & Le)].
{ destruct(YaQ YI Yht x)as(k & Debit).
destruct(YcEz x y child k M Ch A B Call Debit)as(_ & Mem & Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
split;[|exact(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y Seed D Byte(fun a _=>Mem a))].
exact(Yfa4 cacheTag x y Yht None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT Call
(fun q _=>Keys q)(fun a _=>Mem a)Seed). }
destruct Seed as(Rx & item & address & L & (Placed & C) & Gaps & Loc & High & Rows & Saved).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose proof(YhY x bs tx msg fence first owns X Rt Rx)as Both.
assert(R:Ypb x child)by(right;exists bound,account,storage;auto).
split.
2:{ exact(YhYA x y child bs tx msg fence first bound account storage _ M Ch Fr Access Links Both
(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))
ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call). }
destruct(Yb6A x y child bs tx msg fence first _ M Ch Fr R Links Both
(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))
ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call)as(Post & Keep & _).
destruct(YgXU bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)kb BL LT
x y child bound account storage ws item L M Ch Fr Access Links Call C Rows)as(New & Final).
split;[exact(Yd8 y bs tx msg fence first X _ Post(fun b len A=>or_intror A))|].
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Final Saved))))).
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;left;left;right;right;right;right;right;split;reflexivity.
+ pose proof(proj1 C)as(_ & _ & _ & _ & Base & _).
unfold YA;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Base;lia.
- exact(YNO y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))
(Yd8 y bs tx msg fence first owns _ Post(fun b len A=>or_introl A))).
Qed.
End TrackCache.
End QdG7.

Module QdG8.
Import QdM Qv1.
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
Import QlV Qb9 Qas QL4 QmL Qcj QY Qyl QU QBk QoU Qap Qf7 QaD QQ Qqk QqM QwM QclV Qb4G Qbp3 QcwI Qbr8 QdG7 QbuI Qiv QjA QN Q8r Qad.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiIO(s t:S)child ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
YYm s ev rec ->Ycp s ev rec ->
Ya s(strlit "child")child ->YG child ->
Ypb s child ->Ybf s child msg ->
evaluate(Yji,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall b len,YcJ s ev b len ->X b len) ->
account_snapshot s t bs tx /\Ycp t ev rec /\Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall b len,YcJ t ev b len ->X b len).
Proof.
intros BL LT M Fr Low Gap Ready Full Ch Child Rdy Links Run Flow Seed Cover.
pose proof Seed as(Rt & item & address & L & (_ & C) & _).
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _).
change(w2n hp<=scratchStart)in Hi.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YDR s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C)as Cache.
pose proof(YhY s bs tx msg fence first _ X Cache Rt)as Both.
destruct(Yb6A s a child bs tx msg fence first _ M Ch Child Rdy Links Both
ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Roll)
as(_ & Keep & High).
assert(H:forall i,i<=232 ->Yj a ev i=Yj s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:YYm a ev rec).
{ refine(Ybv7 s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold Yzi in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:YYm c ev rec).
{ refine(Ybv7 a c ev rec Ra(fun k _=>Y5v a c None k(proj1 Ma)Account)
(Yba5 a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YKC a c ev None(proj1 Ma)Ev Account).
intros j J;apply YaHa;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yo a hp)by(unfold Yo;rewrite(Yavy Yht s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yo c hp)by(unfold Yo;rewrite(Y5v a c None _(proj1 Ma)Account);exact Pa).
assert(W:forall w,YdW s ev w ->memory a w=memory s w).
{ intros w Q;pose proof(Yev s ev rec Full)as Pair.
destruct(YxU s ev rec hp w Pair Fr Ptr Q)as[Prev|[Band|[->| ->]]].
- destruct(YIC s ev rec hp w Pair Fr Ptr Q Prev)as(base & len & Seg & Cell).
exact(Keep base len w(or_intror(Cover base len(or_introl Seg)))Cell).
- apply High;lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia. }
assert(Fa:Ycp a ev rec).
{ refine(YmX s a ev rec Full(proj1(evaluate_invariants _ _ _ _ Roll))_ W).
intros l(h & H0 & V);exists h;rewrite(Yavy Yht s a None(proj1 M)(or_introl eq_refl)Roll);auto. }
pose proof(YdMz a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YcvT s a c ev rec[]hp Fr Fa Pa Hi ltac:(intros p q I;inversion I)
(Ycnb a c ev rec Tail))as(Dc & Gc & Wc & _).
pose proof(YmX a c ev rec Fa Dc Gc Wc)as Fc.
destruct(YkS9 cacheTag s a child bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT M Ch Child Rdy Links Roll Seed)as(Sa & Snap).
pose proof(Yfa4 cacheTag a c Ynh None bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT Account(fun k _=>Y5v a c None k(proj1 Ma)Account)
(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A))Sa)as Sc.
destruct Rc as(St & Fit & Log & Zero).
destruct(YgEg cacheTag c t Yy8 ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT(or_introl eq_refl) (YP _ _ _ _ Account Ma)Fr Low Gap St Zero Fit Log Fc End Flow Sc)
as(Ft & Headers & Bundle & EndSnap).
split.
{ destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
exact(Ycb s a t bs tx Snap
(Ycb a c t bs tx
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X a c Sa D B
(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A)))EndSnap)). }
refine(conj Ft(conj Bundle _)).
intros base len Q;apply Cover.
apply(proj1(YaQj s a ev(Ya6X s a ev rec Full W))).
apply(proj1(YaQj a c ev(Ya6X a c ev rec Fa Wc))).
exact(proj1(YaQj c t ev Headers)base len Q).
Qed.
End TrackCache.
End QdG8.

Module QdG9.
Import QdM.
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
Import QGm Qas QmL Qcj Qyl QU QBk QTm QuS Qm5 QoU Qap Qf7 Qcc Qm4 QaD QQ QwA Qqk QqV Qbp3 QdG8 QcwI QbAm Qc7f QbT9 QbuI QGU QB7 Qiv QeX QN Qai0.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem Yllp(s u t:T)p child top parent prev rest r bs pl rows n bo arr tx log buf msg fence first ws kb:
let builder:=BuilderKeyBuffer buf in
let X:=YnT s((child,top)::(parent,prev)::rest)in
YaK s child top((parent,prev)::rest) ->
YrE s msg ->YtQ s ->
YG parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YYm u parent prev ->Ycp u parent prev ->
mapped u ->Ya u(strlit "child")child ->
((p=Yji /\YG child /\Ypb u child /\Ybf u child msg) \/
((p=YkE \/p=Yyw) /\
Yd0 u parent prev bs pl rows n bo arr tx log builder msg fence first)) ->
evaluate(p,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YadR s u parent ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot u t bs tx /\Ycp t parent prev /\YaDK cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Low Room Ready Full M Ch Cases Run Flow Prefix BL After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YaQj s u parent Prefix)as(Back & Headers).
assert(Both:forall b len,YcJ u parent b len ->X b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|
exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycn u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros ev reg[Eq|[]]b len Part;injection Eq as <- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:Yjs u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Under.
assert(A:YcJ u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists X;auto]. }
destruct Cases as[(-> & Fc & Rdy & Links)|(Which & I)].
{ destruct(YiIO cacheTag u t child parent prev r bs pl rows n bo arr tx log buf msg fence first ws kb X
BL After M Fr Low Room Ready Full Ch Fc Rdy Links Run Flow Seed(fun b len A=>proj1(Both b len A)))
as(Snap & Ft & Post & Cover).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,X;auto]. }
assert(Arms:exists tail,p=Seq Yc0 tail /\(tail=YtA \/tail=YHC)).
{ destruct Which as[->| ->];[exists YtA|exists YHC];split;auto;reflexivity. }
destruct Arms as(tail & -> & Options).
destruct(YoZ Yc0 tail _ _ _
ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto)
(proj1 M)Run Flow)as(z & Merge & Tail).
destruct(Yc11 u z child parent prev bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain LogSpace Merge)as(_ & (St & Fit & Log & Zero) & Fz & _).
destruct(Ykbs cacheTag s u z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb
C Floor Order Fr Gap Full M Ch I Merge Prefix After Seed)as(Snap & ws1 & kb1 & Y & Post & Old & New).
destruct(YgEg cacheTag z t tail parent prev r bs pl rows n bo arr tx log buf msg fence first ws1 kb1 Y
BL After(or_intror Options) (YP _ _ _ _ Merge M)Fr Low Room St Zero Fit Log Fz Tail Flow Post)
as(Ft & Keep & Final & EndSnap).
split;[exact(Ycb u z t bs tx Snap EndSnap)|].
split;[exact Ft|exists ws1,kb1,Y;split;[exact Final|split;[exact Old|]]].
intros b len A;exact(New b len(proj1(YaQj z t parent Keep)b len A)).
Qed.
End TrackCache.
End QdG9.

Module QdHa.
Import QdM.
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
Import Qb9 QL4 Qah QTm Qow Qap Qf7 QaD QQ QwA Qdc Qqk Qac QcwI QafS QbT9 QbdF QbuI QaS5 QN Qad.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Definition dispatch_names:=Eval vm_compute in call_closure 5000[] (Qdc.callees YdO).
Local Definition Yivw f:=existsb(fun g=>bool_decide(g=f))dispatch_names.

Lemma YfQ2(s t:T)p r:
(p=YdO \/p=Yji \/p=YkE \/p=Yyw) ->
mapped s ->evaluate(p,s)=(r,t) ->
forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yao k Yivw _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->|[->| ->]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.

Theorem YiwW(x s u v t:T)p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->Yl u=Yl s ->YG parent ->
evaluate(YdO,s)=(r,t) ->
(p=Yji \/p=YkE \/p=Yyw) ->
evaluate(p,u)=(o,v) ->pop_tail v t parent prev ->
Ycp v parent prev ->
YaDK cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
account_snapshot v t bs tx /\Ycp t parent prev /\
YaDK cacheTag x t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros BL LT M Eq Fr Run Which Arm Tail Full(ws & kb & Y & Bundle & Old & New).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Eq).
assert(Byte:be t=be v).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Arm)as(_ & _ & Bv & _).
rewrite Bt,Bv;exact(f_equal be(eq_sym Eq)). }
assert(Keys:forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals v)k).
{ intros k I;rewrite(YfQ2 s t _ _(or_introl eq_refl)M Run k I),
(YfQ2 u v _ _(or_intror Which)Mu Arm k I).
now rewrite(f_equal globals Eq:globals u=globals s). }
assert(Effects:forall hp,Yo v hp ->w2n hp<=scratchStart ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory v a) /\
YQR v v t parent[] /\forall bs tx msg fence first,Yb1 v t bs tx msg fence first).
{ intros hp Ptr Hi;destruct Tail as(D & G & W & Pass).
split;[intros a A;apply W;left;lia|].
split;[refine(conj D(conj G(conj _ _)))|exact Pass].
- intros a Q;apply W;destruct(YxU v parent prev hp a(Yev v parent prev Full)Fr Ptr Q)as[A|A];[left;lia|now right].
- intros p0 q I;inversion I. }
destruct(Yee0 cacheTag v t parent prev bs pl rows n bo arr tx log buf msg fence first ws kb Y BL LT Full Byte Keys Effects Bundle)
as(Ft & Headers & Next & Snap).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,Y;split;[exact Next|split;[exact Old|]]].
intros b len A;exact(New b len(proj1(YaQj v t parent Headers)b len A)).
Qed.
End TrackCache.
End QdHa.

Module QdHb.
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
Import QaA QgD QlV Qb9 QfR Qa27 Qas Qf7 QaD QOg Qgf QlB Qac QP7 QcwI Qiv QaG QN Qaz QaO Qad Qcd QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ylse(en x:S)parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycp en parent prev ->
Yl x=Yl(Ye2 en parent prev) ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT Full Eq Seed.
set(u:=Ye2 en parent prev)in *.
refine(proj1(proj2(proj2(Yee0 cacheTag en x parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT Full(f_equal be Eq)_ _ Seed)))).
- intros k I;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,Ye2;cbn[set_global set_globals globals].
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros h H Lim.
assert(Same:memory x=memory en)by exact(f_equal memory Eq).
split;[intros;now rewrite Same|split].
+ refine(conj(f_equal memaddrs Eq)(conj _(conj _ _))).
* intros low(hp & P & Bound);exists hp;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
* intros;now rewrite Same.
* intros;now rewrite Same.
+ intros b t m f g;exact(YeA en u x b t m f g
(proj1(YayS en parent prev b t m f g))
(Ya1 u x b t m f g Eq)).
Qed.

Lemma Ylsf(en x:S)parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yau en ->w2n(YE bs)+59<=w2n tx ->
Yl x=Yl(Ye2 en parent prev) ->
Yee x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_ & item & addr & rows0 & (_ & C) & _)Links Gap Eq.
pose(builder:=BuilderKeyBuffer buf).
pose proof(YDR en ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(R:Yak en bs pl rows n bo arr tx log builder msg fence first)
by(exact(Yd8 en bs tx msg fence first _ _ Rt(fun b len A=>or_introl A))).
set(u:=Ye2 en parent prev).
assert(U:Yau u).
{ intros b t B T;unfold u,Ye2 in B,T;cbn[set_global set_globals globals]in B,T;
rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order & Fields & Block).
assert(Keep:forall h,Yo en h ->Yo u h).
{ intros h H;unfold Yo,u,Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h & r & H & Slot & Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(Yhs en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h & r & H & Slot & Tr & W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(Yhs en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YR bs pl rows n bo arr tx log builder fence first).
exact(Ya1 u x bs tx msg fence first Eq O
(proj1(YayS en parent prev bs tx msg fence first)O R)). }
split.
- exact(Yu5 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yb8 u x Eq U)Gap).
- split.
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End TrackCache.
End QdHb.

Module QdHc.
Import QdM Qv1.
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
Import QaTh QmL Qcj QU QTm Qow Qap Qf7 Qcc QaE QaD QQ QOg QwA Qqk QqM Qac QqV QaTZ Qbp3 QaUK QaRk QdG9 QbT9 QdHa QdHb QbdF QbuI QGU QB7 Qiv QxF QN Qaz QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yi2Y(x en mid u:S)parent prev:
YadR x en parent ->Ycp en parent prev ->
(forall a,YdW en parent a ->memory mid a=memory en a) ->
Yl u=Yl(Ye2 mid parent prev) ->
YadR x u parent.
Proof.
intros(D & L & Tab & Vec)Full W Eq.
assert(Same:memory u=memory mid)by exact(f_equal memory Eq).
destruct(Ya6X en u parent prev Full ltac:(intros;rewrite Same;auto))as(D1 & L1 & Tab1 & Vec1).
split;[now rewrite D1|split;[now rewrite L1|split]].
- intros t Slot i Bound;rewrite(Tab1 t Slot i Bound);apply Tab;[now rewrite <-D1|exact Bound].
- intros t Slot i Bound;rewrite(Vec1 t Slot i Bound);apply Vec;[now rewrite <-L1|exact Bound].
Qed.

Theorem YiwU(x en mid s u v last:S)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb empty p o r:
let X:=YnT x((child,top)::(parent,prev)::rest)in
YaK x child top((parent,prev)::rest) ->YrE x msg ->YtQ x ->
mapped s ->YG child ->YG parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl u=Yl s ->Ya u(strlit "child")child ->
Ya7b en parent ->Yh3 en parent ->YER en parent prev ->
Y37 en parent prev rest bs tx msg fence first ->Yaom en bs tx msg fence first ->
YadR x en parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->
Yl u=Yl(Ye2 mid parent prev) ->
((p=Yji /\Ypb mid child /\Ybf mid child msg) \/
((p=YkE \/p=Yyw) /\Yau mid)) ->
evaluate(YdO,s)=(r,last) ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
pop_tail v last parent prev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot mid last bs tx /\Ycp last parent prev /\YaDK cacheTag x last child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C Floor Order M Fc Fr Gap Low Room Ev Cur E Eq Ch Out Fit0 Log0 Resources Roots Prefix Effect Sw Arms Dispatch Run Flow Tail BL LT Addr Seed.
assert(G:globals u=globals s)by exact(f_equal globals Eq).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Eq).
destruct(Yd0O en mid u child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit & Log & Full & Pl & Zero & _).
assert(Ready:YYm u parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YD in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YD;now rewrite G. }
pose proof Effect as(_ & (Full0 & (D & Grow & W & _) & _) & _).
pose proof(YmX en mid parent prev Full0 D Grow W)as FullMid.
pose proof(Ylse cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT FullMid Sw Seed)as SeedU.
assert(Which:p=Yji \/p=YkE \/p=Yyw)by tauto.
assert(Body:account_snapshot u v bs tx /\Ycp v parent prev /\YaDK cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yllp cacheTag x u v p child top parent prev rest o bs pl rows n bo arr tx log buf msg fence first ws kb
C Floor Order Fr Gap Low Room Ready Full Mu Ch _ Run Flow(Yi2Y x en mid u parent prev Prefix Full0 W Sw)BL LT SeedU).
destruct Arms as[(Bad & R & L)|(Good & Success)].
- left;exact(conj Bad(conj Fc(conj(Y6w mid u child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)
(Ym7 mid u child msg(f_equal memory Sw)L)))).
- right;exact(conj Good(conj(proj1 Ready)(Ylsf cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X Seed Success Addr Sw))). }
destruct Body as(Snap & Fv & Bv).
destruct(YiwW cacheTag x s u v last p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first
BL LT M Eq Fr Dispatch Which Run Tail Fv Bv)as(EndSnap & Post).
split;[|exact Post].
refine(Ycb mid u last bs tx _
(Ycb u v last bs tx Snap EndSnap)).
exact(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X mid u Seed
(f_equal memaddrs Sw)(f_equal be Sw)(fun a _=>f_equal(fun m=>m a)(f_equal memory Sw:memory u=memory mid))).
Qed.
End TrackCache.
End QdHc.

Module QcwJ.
Import QdM.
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
Import QzZ QaTh QmL Qcj QY QU QTm Qjq Qcz QoU QcW Qap Qf7 Qcc QaD QQ QOg QwA Qqk Qab Qac Qof QqV Qbp4 QakJ QaeU QaTZ QbHw QaUK Qbr9 QaRk QdHc QbT9 QalV QbuI QGU QB7 Qiv QxF QjA QN QQ9 Qa3 Qaz QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfLe(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
let X:=YnT base((child,rec)::(parent,prev)::rest)in
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
Yiq en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
forall ws kb,Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.

Lemma YhvX(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws kb:
let X:=YnT base((child,rec)::(parent,prev)::rest)in
YaK base child rec((parent,prev)::rest) ->
YrE base msg ->YtQ base ->YadR base en parent ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
Yau en ->Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
mapped en ->YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
YG child ->w2n child+280<=w2n parent ->Ya7b en parent ->Ybhl en child parent ->
Yh3 en parent ->YER en parent prev ->Ycp en parent prev ->
Y37 en parent prev rest bs tx msg fence first ->Yaom en bs tx msg fence first ->
Ybf en child msg ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
YG p /\w2n child+280<=w2n r /\Ycp en p r) ->
(forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->evaluate(Yco,sn)=(None,mid) ->Ypb mid child) ->
Yb5k en parent prev rec ->
YcvS en z child rec parent prev rest bs tx msg fence first ->
YfLe base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
account_snapshot en z bs tx /\Ycp z parent prev /\YaDK cacheTag base z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C0 Floor Order Prefix BL LT Addr Links Seed M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Pack Restore Output Sites Deposit.
pose proof Chain as(A & R & Sp).
assert(Link:exists kind message,Yiq en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct(Yc12 en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)
as(s & last & At & Ev & Cur & Ch & K & Msg & E & Switch & Call & End).
assert(Window:kind<>n2w 2 ->forall p v,(p=Yji \/p=YkE) ->
evaluate(p,s)=(None,v) ->Ywl v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_ & Eq & Off & Size)|(Bad & _)];[|contradiction].
exact(YdJB en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size
Which Done(YdGI en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YdMy en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)
Ev K Ch E At Fr Low Gap Flow Call Window)as(p & x & v & o & Eq & C & CaseP & Path & Body & Out & Tail).
assert(Which:p=Yji \/p=YkE \/p=Yyw)by tauto.
assert(Middle:exists mid ws1 kb1,Yl x=Yl(Ye2 mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=Yji /\Ypb mid child /\Ybf mid child msg) \/
((p=YkE \/p=Yyw) /\Yau mid)) /\
Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx).
{ destruct Switch as[(_ & F & _)|(Two & sn & mid & Path0 & F & K0 & Ch0 & Msg0 & Pre & Saved & Sw)].
- exists en,ws,kb;split;[exact(eq_trans Eq F)|split].
+ split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full|split].
* split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
* split;[intros Q Qr;exists Q;split;[exact Qr|intros;assumption]|intros;assumption].
+ split;[|exact(conj Seed(Yja en bs tx))].
destruct Which as[Bad|Good];[left;exact(conj Bad(conj(proj1 Support)Child0))|right;auto].
- subst kind.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(_ & (High & Pass & Park) & Fail & Success).
destruct(Deposit result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved ws kb Seed)
as(ws1 & kb1 & New).
destruct(YaAM en sn mid M F Pre)as(Dom & Grow).
exists mid,ws1,kb1;split;[exact(eq_trans Eq Sw)|split].
+ exact(conj High(YbFz en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park)).
+ split;[|exact New].
assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid)).
destruct CaseP as[(_ & [(NZ & Bad)|(Zero & Good)])|(Ne & _)].
* left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite <-E160]].
* right;split;[now right|apply Success;now rewrite <-E160].
* exact(False_rect _(Ne eq_refl)). }
destruct Middle as(mid & ws1 & kb1 & Sw & Effect & Arms & New & Snap).
destruct(YiwU cacheTag base en mid s x v last child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ws1 kb1 empty p o(Some result)
C0 Floor Order(path_mapped _ _ _ _ M At)Fc Fr Above Low Gap Ev Cur E Eq C ParentOut Fit Log Resources Roots Prefix Effect Sw Arms Call Body Out Tail BL LT Addr New)
as(More & Packet & a & b & Y & Bundle & Old & Covers).
split;[exact(YdM en last z bs tx(eq_sym End)(Ycb en mid last bs tx Snap More))|].
split.
- exact(YmX last z parent prev Packet(f_equal memaddrs(eq_sym End))
ltac:(intros l;rewrite(f_equal globals End:globals last=globals z);trivial)
ltac:(intros;rewrite(f_equal memory End:memory last=memory z);reflexivity)).
- exists a,b,Y;split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym End)Bundle)|].
split;[exact Old|].
intros q len Part;apply Covers;unfold QoU.YcJ,Yef,Yj in *.
rewrite(f_equal memory End:memory last=memory z);exact Part.
Qed.
End TrackCache.
End QcwJ.

Module QcMo.
Import QdM.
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
Import QaHy Qab5 Qae7 QY QU QdI Qjq Qcz QcW Qap Qcc QQ Qac QdG6 QbUa QcwJ QB7 Qiv QN Qa3 QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YkOV(base en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
let X:=YnT base((child,rec)::(parent,prev)::rest)in
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
Yiq en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
returned_deposit en en mid child message ->
forall ws kb,Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.

Theorem Yiro base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->YG child ->Yau en ->YbH bs tx log bo arr floor ->
YkOV base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YfLe cacheTag base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Fc Links Bounds Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved ws kb Seed.
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ exists ws,kb.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YaNQ sn mid child Ms K C Err Pre)as(e & w & E & W & End).
exact(YdRF cacheTag en mid bs pl rows n bo arr tx log buf msg fence first floor ws kb _ M Links Bounds
(ex_intro _ e(ex_intro _ w(conj(eq_trans E Eq)(conj W End))))Seed). }
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YaqP Qcz.finish_body en sn mid child message(Yac _ _ _ _ Path)
(proj1 M)K C Msg Z Pre)as(d & done & At & Kid & Name & Frame & Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv & Body & End)|(err & h & last & Body & Hit & Err & Caught & Handler & End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
exact(Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved Ret ws kb Seed).
- exists ws,kb.
exact(YhXy cacheTag en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb _
M Fc(proj1 Chain)Empty Links Bounds F Body Caught Err Handler End Seed).
Qed.
End TrackCache.
End QcMo.

Module Qc7g.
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
Import QaA QiD Qku QzZ QhC QaG2 QaTh Qa5L QdA Qas QY Qep QdI QR6 Qgw Qfq Qcz Qjy QQO Qan Qdu QZ Qa1 Qap Qf7 Qcc QaE QaV Qj8 QaZ QQ QbS Qxg QwM Qcf QJ Qcn Qac Qlc QqV Qmz QyD QcMo QakJ QbgM QadH QaUK QyB Q4w Qbr9 QaRk QaVy Qbp5 Q59 QcwJ Qccy QbuI QGU QB7 Qiv QxF QN QG Qbh Qaz QuE QnQ QcC Qae.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YfYb(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
forall mid ep en result z,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached YU(dec_clock x)Qcz.finish_body en ->Yl en=Yl ep ->
mapped en ->evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
forall ws kb,Yba start ws ->FLOOKUP(globals x)Yd2=Some(ValWord kb) ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(YnT x((child,rec)::(parent,prev)::rest)) ->
reached QG.entry_call start Qcz.finish_body en ->
YG child ->Yau en ->Ybt en log ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
forall message key,Yj en message 32=panSem.Word key ->
w2n child+280<=w2n(message+n2w 32)%w ->Yb4 en bs tx msg fence first key ->
YeUa cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb
(YnT x((child,rec)::(parent,prev)::rest)).

Theorem YiLB(start x y:T)bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->
Ybt x log ->mapped x ->YbL start x ->Yt4 start x ->
Yrv x bs tx msg fence first ->YrE x msg ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->
w2n(YE bs)+59<=w2n tx ->Yau x ->
YbH bs tx log bo arr floor ->
YtQ x ->
Ym4 bs tx msg fence first x ->
Ybpc x y bs pl rows n bo arr tx log buf msg fence first ->
YasD start(clock y) ->YaQu start ->YbNt x ->Yb8a start x y ->
YfYb start x y bs pl rows n bo arr tx log buf msg fence first ->
YfYw cacheTag start x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Order Keys Sites Get Clear Saved Support Deposit
child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed.
assert(Before:Ycp x parent prev).
{ destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
exact(Packets parent prev(or_introl eq_refl)). }
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ylf _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaJ _ _ _ N))))as BaseChild.
assert(Older:forall p r,List.In(p,r)rest ->YG p).
{ intros p r Old;exact(proj2(Ylf _ _ _ _ _ N p r(or_intror Old))). }
destruct(Ybv5 start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn & LinksEn & Move & ChildEn & High & Transfer).
destruct Warm as(ev0 & rec0 & wa & wb & _ & _ & _ & (Ev0 & _) & Rt & _ & Child0).
unfold YD in Ev0;rewrite A in Ev0;injection Ev0 as <-.
pose proof(Move(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y37 en parent prev rest bs tx msg fence first).
{ refine(Yb5Z x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets. }
assert(RootEn:Yaom en bs tx msg fence first).
{ exists(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(YmX x en parent prev Before D0 G0 W0)as Packet.
pose proof(Ybcz start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(Ya99 x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:Yh3 en parent).
{ unfold Yh3,Ybh in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YER en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(YarV x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(YaVa start x en child rec _ Bank Chain(Ycz _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Parent:memory x rec=panSem.Word parent /\Yj x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail & E0);injection E0 as <- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent & Previous).
pose proof(proj1(proj1(YaJ _ _ _ N)))as Fc.
assert(Finish:Yaf(Some result))by(destruct Flow as[(rv & ->)|(exn & ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YasD start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn & Fields & Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_ & _ & _ & b & q & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & _ & _ & _ & Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
pose proof(YdLa start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YdJD start x en child rec parent prev rest Bank Chain
(Saved parent rec B Parent)(Ycz _ _ _ Ex)Fr High)as Output.
assert(EntryKey:YakC bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(Ycz _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaJ _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply(proj1 High);change(w2n Yy)with scratchStart.
destruct Fc as(_ & Roof & _);rewrite Yq by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key & Cell & AboveKey & Held).
exists key;split;[|exact(conj AboveKey(Yb2 x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite(proj1 High);[exact Cell|change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
YPB en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yb5Y x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(Y7I mid ep(proj1 Mm)Call)as[Same|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
+ rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+ destruct(YbMe e last W)as[->|(snap & cnt & _ & Name0 & Lt)].
* assert(Eq0:Yl en=Yl x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
* rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YcvV en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
pose proof Geo as(BL & LT & BA & AT & _).
refine(YhvX cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws0 kb0
Chain Floor Order(Ya6X x en parent prev Before W0)BL ltac:(lia)Addr LinksEn Seed Me Ce WordEn Fr PrevLow
Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0)
(Yck3 x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets)High Transfer)
Restore Output
(Yc2U start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(YlK YU(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)
Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths)
(Yiro cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me Fc LinksEn Geo _)).
intros rv message empty0 Flow0 Run0 Chain0 Empty0 Link sn done Path Eq K Ch0 Msg0 Pre Saved0 Ret ws1 kb1 Unused.
destruct(EntryKey(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))as(key & Slot & AboveKey & Held).
exact(YkNR cacheTag en done child message bs pl rows n bo arr tx log buf msg fence first ws0 kb0 _
BL ltac:(lia)Me(proj1 Chain0)Fc LinksEn Ret Seed
(Deposit child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed HitEn Fc LinksEn
(YlK YU(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)
Cursor message key Slot AboveKey Held)).
Qed.
End TrackCache.
End Qc7g.

Module Qc7h.
Import Qnb QaSI.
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
Import Qhq QdI Qau Qdi Qa1 Qbj Qaj Qc6 QbE Qa5 QQ QaQ Qcy Qab Qai QaH QJ Qac Qxm QjU QiS QyD QyB Q59 Qccy Qc7g Qvb QvV Qje QaGA Qaa QN QG Qay Qaz.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YdL9(start head:T) (lower:N) (bs pl rows n bo arr tx log buf msg fence first:word 64) (Live:T->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->YqW start bs pl rows n bo arr tx log buf msg fence first x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yl y<>Yl x ->
YbM(dec_clock x)y j ->Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y /\
YgEd x y bs pl rows n bo arr tx log buf msg fence first.

Theorem YllU input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->cut<=high ->
YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
high+1<=clock y ->source_work YI YU(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Yl y<>Yl x ->YbM(dec_clock x)y j ->
(forall cacheTag,YfYb cacheTag start x y bs pl rows n bo arr tx log buf msg fence first)) ->
YdL9 start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr Deposit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
assert(Low:cut+1<=clock y)by lia.
pose proof Head as((Bx & Keys) & _ & _ & Journal).
destruct(Journal Pre Lx x eq_refl)as(_ & Sponge & BL & LT & Warm & Links0 & Links & Names).
refine(YkbE input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Inv Links Geo _).
pose proof Inv as(Full & Floor & Own & Order & _).
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
pose proof(YbRG input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
pose proof(Yn _ _ _ _ _ _ H(Ycf head x Pre))as HitX.
intro cacheTag.
refine(YiLB cacheTag start x y bs pl rows n bo arr tx log buf msg fence first floor
M Base Sponge Names(path_mapped _ _ _ _ M HitX)Bx Full Own Floor Warm Addr Links Geo Order Keys _
(YaVL input ctxt s0 k(cut+1) (clock y)D U P Low)
(YaT0 input ctxt s0 k D)Saved Support(Deposit x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag)).
intros child rec parent prev rest Chain Fr Gap St Obs Before count Name Pos.
destruct(YdME input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D HitX Chain ltac:(lia)Inv)as(ws & kb & _ & _ & _ & item & address & L & _ & _ & _ & _ & Rows & Sep).
refine(YgZI x _ bs pl rows n bo arr tx log buf address msg fence first(w2n tx)L Rows _).
intros r I b len c size(p & q & J & Seg)Part.
apply(Sep r I b len c size);[left;exists p,q;split;[now right|now left]|exact Part].
Qed.
End Qc7h.

Module Qa0p.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qjk QcF Qan.
Local Definition Ydrr(p:prog 64):bool:=match p with
|DecCall k _ f _(Seq(panLang.Call _ name _) (DecCall eq _ cmp _ _))=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256" /\eq=strlit "eq" /\cmp=strlit "memeq")
|_=>false end.
Definition before_deposit:=outside_names(map strlit["create_finish";"depth0_prepare";"execute_block";"finish_child";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_code";"set_delegation"]).
Example deposit_after_init_checked:
forallb(cut_entry Yd6 Ydrr before_deposit)(functions guestAst)=true /\
Ye0 Yd6 Ydrr before_deposit QG.entry_call=true /\
Ye0 Yd6 Ydrr before_deposit(Yh guestFn_set_code)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjcG input ctxt s0 k root sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ye0 Yd6 Ydrr before_deposit root=false ->
reached QG.entry_call start root sys ->
reached root sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaD=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n YF<=w2n bs.
Proof.
intros D start Bad Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed & Safe & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YaBP input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
destruct(YaBQ input ctxt s0 k st D Visit)as(hp & H & Hi & owner & tab & B' & Slot & Floor & _);rewrite B in B';injection B' as <-.
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.



Theorem YjdW input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)sys ->
reached(Yh guestFn_set_code)sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaD=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n YF<=w2n bs.
Proof.
intros D start;exact(YjcG input ctxt s0 k _ sys p u D(proj2(proj2 deposit_after_init_checked))).
Qed.
End Qa0p.

Module QaQJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJn QeH QT Qah QaU Qba Qb4 Qbk Qc8 Qaf Qs2 QJ Qaa QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbcb Qa0p.
Theorem Yb7h input ctxt s0 k en p u bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)en ->reached(Yh guestFn_set_code)en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad Root)as(q & st & Q & At & Path).
pose proof(Yc9 Yd6 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Path Local)as Full.
destruct(YCZ input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j & Lo & Hi & J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(YN _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable & JK) & _).
rewrite(proj2(Yam _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QaQJ.

Module QbAu.
Import QZj QaFJ QdM QNS.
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
Import QhC Qau2 QJu QvN QeD QYe QDP Qas QT QBZ QU QdI QaD QQ Qa6 Qab QJ QP7 Qacu Qiv QaG QN Qaq QdY QG Qaz QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgHO(boot u last:S)bs pl rows n bo arr tx log buf msg fence first ca v ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped boot ->reached QG.entry_call boot(Yh guestFn_modify_state_commit)u ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yak u bs pl rows n bo arr tx log builder msg fence first ->
Yau u ->Ybt u log ->
FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
Ya u(strlit "addr")ca ->Yb4 u bs tx msg fence first ca ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) ->
YZ7 bs tx msg fence first u last ->
Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot u last bs tx.
Proof.
intros builder Map Path Order High After R Links(Ju & Cap)Buf A Created Body(_ & _ & Move & _)Bu.
pose proof(Yu5 u bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(F & Fields & _).
assert(New:Ybu u bs pl rows n bo arr tx log builder msg fence first)
by(exact(conj R(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Ycv bs tx msg fence first u ca)by(now right).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(YkR u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(YbcK bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot u last v ca inner ws item kb
Map Path Base Span Gap Order High After New Buf Rows Cache A(YMD _ _ _ _ _ _ _ Ku)Body)as(Snap & Rend & Cend).
split;[split;[exact(Move sel RT)|]|exact Snap].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(YgX u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(ReadTx:Yol tx ca \/Yb4 u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
destruct New as(Rm & Idx & Floors & All).
destruct(YbRP u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Map Path)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & _ & _ & Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QbAu.

Module QbAv.
Import QbHC Q81 QaR QaT Qae.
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
Import QaA QaWZ Qas QY QT QU Qp7 QZ QaD QQ Qab QJ QaqX Qa7j QdM QaJQ Qie Qbf QaG QN Qaq QG Qaz QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yh5d {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YCk(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V
(reached_root _ _)Run)as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:YZ en bs tx msg fence first owns).
{ refine(YU5 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 48=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ycb s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdM en fin t bs tx Ft _).
refine(YbAu en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 48 32 32 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.

Import QZj QaFJ QdM QNS.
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
Import QaA QbT QJu QaAq Qci9 QvN QTB QDP Qas QY QT QU QdI QaD QQ Qab QJ QazN Qacu Qiv QaG Qac0 QaR QN Qaq QG QaO QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.

Lemma YdNT(start origin s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first tab key value ret ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start(Yh guestFn_jset)s ->
Yak origin bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Yanb origin s bs tx msg fence first key ->
(forall a,Yct key 32 a ->YA key 32 a) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybt s log ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YZ7 bs tx msg fence first s t /\Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot s t bs tx.
Proof.
intros builder M At Orig Links Hash Q Before After Names Slot T K V Run
(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
pose proof(YdNU origin s t bs pl rows n bo arr tx log builder msg fence first tab key value ret
(path_mapped _ _ _ _ M At)Orig Links Hash Q Before After Names Slot T K V Run)as E.
split;[exact E|].
split;[split;[exact(proj1(proj2(proj2 E))X RT)|]|].
2:{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
exact(Yh5d s t bs pl rows n bo arr tx log builder msg fence first tab key value ret
(path_mapped _ _ _ _ M At)R Before After(proj1 Names) (proj2 Names)Slot T K V Run). }
assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(YkR s ws bs item(proj1 Cache)Placed)as(Base & Span).

pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:YZ s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & Tx & _).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
destruct(YCD _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Bound.
destruct(YgJk start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)inner ws item kb
M Before ltac:(lia)After T K V ltac:(cbn;tauto) (conj Dom Slot)Rows Base Span Cache Gap At Run ltac:(lia))as(Rend & Cend & Keep).
{ intros hp r H A Tr;right.
pose proof(YcSx s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
exact(proj2(Yczc s tab key hp r(YbxR s tab key K0)H A(proj1 Tr))). }
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a Low High;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- lia.
Qed.
End TrackCache.
End QbAv.

Module QdHd.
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

Import QT Qah QaU Qba Qlj Qa0p Qbk Qdj Qcs Qaf QJ Qaa QiO QN QG QhV.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Theorem Yiq3 input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)sys ->
reached(Yh guestFn_set_code)sys p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct deposit_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _
(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3z input ctxt s0 k st D Visit).
Qed.
End QdHd.

Module QbAw.
Import QZj QaFJ QdM QNS.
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
Import QhC Qas QT QU Qan Qaj QaD QQ Qai QJ Qcn Q0T QP7 QyB QdHd Qacu Qiv Qaa QaG QN QG Qaz QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.

Lemma YgHP input ctxt s0 k lower sys en t target rv bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let root:=Yh guestFn_set_code in
reached QG.entry_call start root sys ->reached root sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yba start ws ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yau en ->Ya en(strlit "addr")target ->Yb4 en bs tx msg fence first target ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YZ7 bs tx msg fence first en t /\Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot en t bs tx.
Proof.
intros D start builder root Sys Hit U P Floor Gap BL LT Work R Links Key New Run Time Seed.
pose proof(YaVL input ctxt s0 k lower lower D U P(N.le_refl _)en t target rv bs pl rows n bo arr tx log builder msg fence first
(Qaa.Yn _ _ _ _ _ _ Sys Hit)Floor Gap R Links Key(or_intror New)Run Time)as E.
split;[exact E|].
destruct Seed as(Rx & item & address & L & Place & Gaps & Loc & High & Rows & Saved).

pose proof(Yu5 en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
destruct(Yax9 input ctxt s0 k lower root sys en t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)L target rv ws item kb
D(fun p u=>Yiq3 input ctxt s0 k sys p u D Sys)Map Sys Hit U P
(conj Place Rows)BL LT Floor Work(or_intror(YkJ en bs tx msg fence first target New(proj2(proj2 Ix))))Key Run Time)as(Post & Next).
split;[split;[exact(proj1(proj2(proj2 E))X Rx)|]|].
2:{ exact(Y7O input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Sys Hit)U P Run Time Floor R target
(or_intror(YkJ en bs tx msg fence first target New(proj2(proj2 Ix))))Key). }
exists item,address,L;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Saved))))).
Qed.
End TrackCache.
End QbAw.

Module QbDZ.
Import Qv1 QdM.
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
Import QaA QbT QjB QGw QaCN QaAq Qcvf Qh0 QvN Qpa QfR QaAp Qas QT QU Qiu Qqa QaD QbY Qnq QdL QQ Qab QlC QJ Qac Qub Qiv Q8g QpP QaG QN Qaq QIP Qad QcC Qae.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.

Lemma Yefl {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
w2n ws<=w2n bs ->Yb7 x ws bs ->YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
Yb7 y ws bs /\YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros LowWs P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yh4 x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len a R W;apply Keep.
{ unfold YA in W;destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Earlier & Tree).
pose proof(Ytb x hp item Tree base len Seg);lia. }
pose proof(Ykw x hp ws item Low Ready base len R);unfold YA in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(Yqk x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros a Cell;apply Keep;[pose proof(YHe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell);lia|].
exact(Ysq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma YkjS(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier ret:
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first in
w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->
mapped s ->Tables s ->Yau s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
account_snapshot s en bs tx /\
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X /\
reached(Yh guestFn_set_code)s YiA en /\
mapped en /\Tables en /\Yau en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")len /\
Ya en(strlit "code")ptr /\Ya en(strlit "addr")key /\
(forall a,Yct hp 32 a ->YA hp 32 a) /\
Yanb s en bs tx msg fence first hp /\Yfe s en tx msg /\Yqj s en bs tx msg /\
YjD s en /\YDA s en bs tx msg fence first /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(Yb0d s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=Yaa hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(Ymq _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(Ya81 s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YMx s en bs tx msg fence first hp next
(YR bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)
R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _)
(or_intror(Ykg bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U)Links)as Le.
destruct(Ybsm s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P & C & Ext).
exists en,fin,hp;split.
{ refine(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx & item & address & L & (Placed & Prefix) & Gaps & Loc0 & High & Rows & Saved).
split;[exact(Yd8 en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(Yefl s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next
Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+ intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intros a A U;apply W;[lia|now left].
- exact(YdyA s en bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)hp next L
BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(Yayt s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(Yc7 s hp p H Ptr)in Bound;lia].
Qed.
End TrackCache.
End QbDZ.

Module QbAx.
Import Qv1 QdM.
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
Import QaA QgD QbT QGw QakH Qb9 Qpa Q9Y QaG1 QaAp Qas QY QT QU Qqa QaD QbY QQ Qab QJ QaW Qac Qof QAv QbDZ QaVy Qacu Qiv Qh5 Qaa QaG QN Qaq QIP Qbo QcC.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YgHR bs tx msg fence first pl rows n bo arr log buf ws kb X(s t:state 64 HostMemory.HostMemory)ptr len key st pad frontier ret lower:
let builder:=BuilderKeyBuffer buf in
let Hold:=fun u:state 64 HostMemory.HostMemory=>Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X in
w2n frontier<=w2n ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Hold s ->
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->
mapped x ->Yaxz bs tx msg fence first s x hash ->(forall a,Yct hash 32 a ->YA hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Hold x ->YZ7 bs tx msg fence first x y /\Hold y /\account_snapshot x y bs tx) ->
(forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Yaxz bs tx msg fence first s x hash ->Ya x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Hold x ->YZ7 bs tx msg fence first x y /\Hold y /\account_snapshot x y bs tx) ->
Hold t /\account_snapshot s t bs tx.
Proof.
intros builder Hold Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YkjS cacheTag s t bs pl rows n bo arr tx log buf msg fence first ws kb X ptr len key st pad frontier ret
Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run)
as(en & fin & hp & Snap & Held & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & Ext & High & Preserved & Updates & Back).
assert(Initial:Yaxz bs tx msg fence first s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YKg s en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yd4 en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached YiA en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaN _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Yaxz bs tx msg fence first s x hp /\Hold x /\account_snapshot s x bs tx).
assert(Current:forall x,I x ->Yak x bs pl rows n bo arr tx log builder msg fence first).
{ intros x(((_ & _ & P & _) & _) & _);exact(P(YR bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E(Px & Hx & Sx);split;[|split;[exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT E Hx)|exact(YdM s x y bs tx E Sx)]];pose proof Px as((L & _) & _).
apply(YakL bs tx msg fence first s x y hp Px).
refine(conj(Yb8 x y E L)(conj(YKg x y(Ymc x y E))
(conj(Ya1 x y _ _ _ _ _ E)(conj _
(Ygl x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)E). }
assert(Pfin:I fin).
{ refine(YcBd en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(conj Held Snap))).
- intros x Px;destruct(Current x Px)as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
destruct Px as(Px & Hx & Sx);split;[|split;[exact(Yboo cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X p top BL LT Frame Keys Hx)|
exact(Ycb s x y bs tx Sx
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y p Hx
(table_heap_before _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)
(fun a _=>table_older_words _ _ _ _ Frame a))) ]].
apply(YakL bs tx msg fence first s x y hp Px).
destruct(YaWg x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P & Rec & Rep).
refine(conj(YsY x y bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)
p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+ apply YKg.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
* intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
* split;[exact D|intros low(q & Q & Bound)].
exists top;split;[exact T|rewrite(Yc7 x p q H Q)in Bound;lia].
+ apply(Yayt x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot(Px & Hx & Sx)Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
destruct(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty Hx)as(E & Hy & Sy);exact(conj(YakL bs tx msg fence first s x y hp Px E)(conj Hy(Ycb s x y bs tx Sx Sy))).
- intros b x y v Which Hit Inh(Px & Hx & Sx)Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
destruct(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty Hx)as(E & Hy & Sy);exact(conj(YakL bs tx msg fence first s x y hp Px E)(conj Hy(Ycb s x y bs tx Sx Sy))). }
exact(proj2(Move fin t(YP _ _ _ _ Run M)Back Pfin)).
Qed.
End TrackCache.
End QbAx.

Module QdHe.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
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
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import QaQJ QbAu QbAv QbAw QbAx QaVy Qiv QDP Qas Qcn Qai QaD Qht Qa6.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).


Lemma Ykj1 input ctxt s0 k lower(en z:state 64 HostMemory.HostMemory)result child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(result,z) ->lower<=clock z ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->Ybt en log ->
(exists key,Yj en message 32=panSem.Word key /\
w2n child+280<=w2n(message+n2w 32)%w /\Yb4 en bs tx msg fence first key) ->
YeUa cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start M Base U P Reach End Cut Before After Work Names(addr & Target & Above & Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run Seed.
pose proof(YaN _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof Seed as(_ & item & address & L & (Placed & Cache) & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Rx & _) & _) & _).
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Wbase & Span).
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(Yb2 en x bs tx msg fence first key Pass Held)as Made.
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
pose proof(Yn _ _ _ _ _ _ Reach At)as Root.
pose proof Rx as(_ & _ & _ & _ & _ & _ & _ & BL & _ & _ & _ & _ & Bs & Ts & _).
assert(Jx:Ybt x log)by exact(YlK Qcz.finish_body en _ x log(proj1 Me)ltac:(split;reflexivity)At Names).
pose proof(proj2(Yb7h input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(Low:w2n YF<=w2n bs)by(pose proof(proj1 Work);lia).
exists ws,kb.
refine(YgHR cacheTag bs tx msg fence first pl rows n bo arr log buf ws kb X x y hp len key _ _ _ rv lower
(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(Yabk start x M Base Root)Low Run ltac:(lia)_ _).
- intros u v w tab desc hash Hit Mu((Lu & _) & Hash)Q T K V Slot Body _ Hu.
refine(YdNT cacheTag start x u v bs pl rows n bo arr tx log buf msg fence first tab hash desc w ws kb X
M(Yn _ _ _ _ _ _ Root Hit)Rx Lu Hash Q Before After _ Slot T K V Body Hu).
exact(YlK Qcz.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At Hit)Names).
- intros b u v w hash Which Hit Mu((Lu & _ & Pu & _) & _)Name Body TimeV Hu.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Pu base Rx)as Ru.
pose proof(Yb2 x u bs tx msg fence first key Pu Made)as Ku.
destruct Which as[->| ->].
+ exact(YgHP cacheTag input ctxt s0 k lower x u v key w bs pl rows n bo arr tx log buf msg fence first ws kb X
D Root Hit U P Low ltac:(lia)Before After Work Ru Lu Name Ku Body TimeV Hu).
+ assert(Ju:Ybt u log)by exact(YlK Qcz.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At Hit)Names).
pose proof Ru as(h & _ & _ & _ & _ & _ & Lim & BLu & TL & MF & Ff & Fh & Bu & Tu & _).
pose proof(proj1(Yb7h input ctxt s0 k x _ u bs tx log D Root Hit Bu Tu(proj1 Ju)BLu))as Buf.
assert(Order:Yah bs tx)by(split;[apply YlI;lia|lia]).
assert(E:YZ7 bs tx msg fence first u v).
{ pose proof(YaT0 input ctxt s0 k D)as Clear.
refine(YdNV bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+ intros i j r tab value Site Mi(Li & _ & Pi & _)Slot T K V Ev.
refine(YcwD i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
* right.
exact(Yb2 u i bs tx msg fence first key Pi(Yb2 x u bs tx msg fence first key Pu Made)).
* exact(YlK Qcz.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))Names).
+ intros i j r Site Mi Step Ev.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li & _ & Pi & _).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(Yn _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(YlK Qcz.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }

exact(conj E(YgHO cacheTag start u v bs pl rows n bo arr tx log buf msg fence first key w ws kb X
M(Yn _ _ _ _ _ _ Root Hit)Order Gap After Ru Lu Ju Buf Name Ku Body E Hu)).
Qed.
End TrackCache.
End QdHe.

Module QtQ.
Import Qnb.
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
Import Qhq QdI Qau Qdi Qa1 Qbj Qaj Qc6 QbE Qa5 QQ QaQ Qcy Qab Qai QaH QJ Qac Qxm QjU QiS QyD QyB Q59 Qccy Qc7g Qvb QvV Qje QaGA Qaa QN QG Qay Qaz.
Import Qc7h QdHe.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem Ya0y input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->cut<=high ->
YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
YdL9 start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
refine(YllU input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Res H High Geo Addr _).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag
child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Ty Out ws kb Work Key0 Seed Hit Fc Links Names Sp message key Cell Bound Made.
destruct Geo as(BL & Bo & Arr & Tx & _).
exact(Ykj1 cacheTag input ctxt s0 k(cut+1)en z(Some result)child message bs pl rows n bo arr tx log buf msg fence first ws kb _
D M Base U P Hit BodyRun ltac:(lia)BL ltac:(lia)Work Names(ex_intro _ key(conj Cell(conj Bound Made)))).
Qed.

Theorem Yblp input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->cut<=high ->
YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
YfaM start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
destruct(Ya0y input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step)as(Store & Motion & _).
exact(conj Store Motion).
Qed.
End QtQ.

Module Qa5V.
Import Qkc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qku Q8w Qas Qgw Qk7 Qia Qfq QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QaD QbE Qa5 QQ QaQ QbS Qcy Qab Qkv Qxg Qai QaH QcO Qzr Qsl Qq5 Qe6 Qfg Qeo Qor QJ Qac Qag Qv0 Q3O Qs3 QV4 QqV Qmz QGU Qi0 QB7 QcY Qaa QN QpU QG Qay Qbh.
Import QiS.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qje QAr.
Local Opaque evaluate Yi guestAst.
End Qa5V.

Module QcMp.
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
Import QaA Qfm QcH QjB Qh0 Qf3 Qas QuV QbN5 QaD QaQ Qcy Qai Qaoq Qe6 Qfg Qeo QJ Qv0 QgK QcbZ Qs3 Qje Qi0 Qcws QaG QaaO Qaq Qar QG Qad QcX.
Import Qavm Qiv.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qw5 QAr Qa5V.
Local Opaque evaluate guestAst.
End QcMp.

Module Qc7i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjM Qfm Qj2 QjJ Qas Qau Qgw Qia Qfq QeJ Qan QaK QZ Qdi Qa1 Qbj Qca Qf7 Qak Qcc QaE QbQ Qaj Qc6 QaD Qj8 QbE Qa5 QQ QaQ QbS Qab Qkv Qai QcL QaH QcO Qsl Qe6 Qfg Qeo QJ Qac Qag Qv0 QA1 QcL6 QaGh Q3O Qs3 QV4 QqV Qmz Qje Qw5 Qi0 QcL7 QcL8 QeX QjA Qaa QaR QN QG Qay Qbh QnQ Qaw.
Import QiS.
Import QB7 QoU.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qacv QAr Qa5V QcMp.
Local Opaque evaluate Yi guestAst.
End Qc7i.

Module QdHf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qj2 Qho Qas Qan QaK Qdi Qa1 Qbj Qca Qak QaE QbQ Qaj QaN Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qai QaH QcO Qe6 Qfg Qeo Qor QJ Qac Qv0 Qp8 QiS Qs3 QV4 Qje Qw5 Qacv Qcx QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qvw QAr Qa5V QcMp Qc7i.
Local Opaque evaluate Yi guestAst.
End QdHf.

Module QdHg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj QdI Qan QaK Qbj QaE QbQ Qqr QaD Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qac Qag Qv0 QwT Qp8 QnF QjU Qlc QiS Quk Qnh Qs3 Qw5 Qvw QkL Qlr Qlv QcU QcY QaR QN Qih QG Qbh Qaz QcC.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qxr QAr Qa5V QcMp Qc7i QdHf.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


End Driver.
End QdHg.

Module Qec.
Import QmW QaKm.
Import QdHg.
Import QAr.
Import Qnb.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QjQ QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU Qlc QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yj8B(start:state 64 HostMemory.HostMemory)lower:=
setter_tables_from start lower /\Yh6 start lower /\
Yig start lower /\
Yc1z start lower /\
Yp0 start(lower+1) /\ YXS start(lower+1) /\
Yf1 start(lower+1) /\ Yvc start lower.

Definition Yb3(start:state 64 HostMemory.HostMemory)lower:=
forall high,lower<=high ->Yj8B start high.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yj8E(start s:state 64 F)lower :=
YaJO start s(lower+1)bs tx msg fence first(payment_history L s) /\
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx L s a lower ->L a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Definition Ybij(start s:state 64 F)lower :=
YjL s lower L /\
Yj8E start s lower.

End Driver.

Lemma YaQd(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
Ybij bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower ->
Ya7h bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry(Fuel & Step & Finish & Dispatch).
destruct(Seeds lower(N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
destruct(YcH _ _ _ U P)as(Up & Sp).
refine(Yj8a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance
(conj Fuel(conj _(conj Step(conj Finish Dispatch))))).
refine(YgCM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
(fun high H=>proj1(proj2(proj2(proj2(Seeds(high+1)ltac:(lia))))))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal
Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlB _ _ _ _ O))input ctxt s0 k D eq_refl Up Sp(YiU _ _ Ready)Auth(Y2t start lower(lower+1)ltac:(lia)Prologue)
ltac:(lia) (proj1 Geo)_ Entry _).
- destruct Geo as(_ & A & B & C & _);lia.
- intros high H Pair Heads Pass.
refine(YbFQ input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At H Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady Pass
(Yblp input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
intros x((R & Link) & _).
exact(conj(proj1 R)(conj(Yd8 x bs tx msg fence first _ owns(proj1 R)Sub)Link)).
Qed.
End Qec.

Module Quh.
Import QAr QaKm.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QjQ QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU Qlc QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Lemma Yaav input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY s)) ->
YjL s lower L ->
YaJO start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
Yakw s(lower+1)bs tx msg fence first L /\
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch.
destruct(Seeds lower(N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
destruct(YcH _ _ _ U P)as(Up & Sp).
split.
- exact(YaX1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch).
- intros x Past On Time.
refine(YeQV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj _ Step))Dispatch x Past On ltac:(lia)).
refine(YgCM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
(fun high H=>proj1(proj2(proj2(proj2(Seeds(high+1)ltac:(lia))))))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal
Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D eq_refl Up Sp(YiU _ _ Ready)Auth(Y2t start lower(lower+1)ltac:(lia)Prologue)
ltac:(lia) (proj1 Geo)_ _ _).
+ destruct Geo as(_ & A & B & C & _);lia.
+ intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))).
+ intros high H Pair Heads Pass.
refine(YbFQ input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At H Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady Pass
(Yblp input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
intros z((R & Link) & _).
exact(conj(proj1 R)(conj(Yd8 z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
Qed.
End Driver.
End Quh.

Module Qam1.
Import Qnb QaSI QaIw.
Import Q59 Qkh QtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QOF QzZ Qkh Qa9Q QaGf QbeQ Qa9P Qa1b QdA QY Qau Qgw Qia QZ Qdi Qa1 Qbj Qap Qf7 Qcc Qaj Qc6 QbE Qa5 QQ QaQ QbS Qab Qxg Qai Qcf QJ QqV Qmz Qbiz QaTY QGU QjA QqG Qaa QN QG Qjp Qad QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QyD.
Import QyB.
Import Qxm Qa3 Qjq QmL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QdA QY Qep Qgw Qcz Qjy Qdu Qdi Qa1 Qbj Qap Qf7 Qcc QaE QaL Qc6 QaV QaZ QbE Qa5 QaQ Qcy Qxg Qai Qcf QJ Qac QqV Qmz QaUK Qaa5 QafS QGU Qaa QN QG QIK Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

 
Lemma YfDQ input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->
forall x y j,QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->YbL start x ->YbM(dec_clock x)y j ->
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
(YasD start(clock y) ->YaQu start ->YbNt x ->Yb8a start x y ->Ydnh start x y bs tx msg fence first) ->
YeG x y bs tx msg fence first.
Proof.
intros D start Layout U P Res H x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
assert(Effect:forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
Yj y msg 32=Yj x msg 32 /\YbNs x y bs tx msg fence first parent prev rest).
{
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
pose proof(YbRG input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YaVL input ctxt s0 k(cut+1) (clock y)D U P Low) (YaT0 input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target & Paths).
split;[exact Target|]. destruct Paths as[(Span & Pass)|
(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Prefix & Suffix & Pass & End)].
- exact(YcvZ x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YcvY x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
}
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(YaLy input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:YdV x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ylf _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above & Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaJ _ _ _ Sub)as((_ & Gap & _) & _).
assert(St:Ya0 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(_ & _ & _ & Pass & _).
exact Pass.
Qed.
End Qam1.

Module QuI.
Import QAr QaKm.
Import Qab Qaa.
Import Qaj QaN.
Import Quh Qam1 QadH Qau Qc6 QbQ Qac Qxg Qmz QqV Q59 QbE Qaa5 QPM.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QjQ QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU Qlc QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Lemma Yart input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY s)) ->
YjL s lower L ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
YaJO start s(lower+1)bs tx msg fence first(payment_history L s).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch.
assert(Map:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YaX1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
 
enough(All:forall(budget:nat)high,lower<=high ->clock s<high+1+N.of_nat budget ->
YC QG.entry_call start high ->YB QG.entry_call start high ->
YaJO start s(high+1)bs tx msg fence first(payment_history L s))
by exact(All(N.to_nat(clock s))lower ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- intros x y j Past On Run Next Lx Ly Time.
pose proof(YaH _ _ _ _(Ycf s x Past)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia.
- destruct(YcH _ _ _ Uh Ph)as(Up & Sp).
pose proof(IH(high+1)ltac:(lia)ltac:(lia)Up Sp)as Earlier.
destruct(Seeds high H)as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
assert(Heads:forall x,live_history L s x ->Yal Yap x=true ->high+1+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(Yaav bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s(high+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre & Past & On & Cut & Same & Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Cases:YaxM start s(high+1)bs tx msg fence first L pl rows n bo arr log buf).
{ refine(proj1(YhcM input ctxt s0 k s high bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp(YiU _ _ Ready)Auth(Y2t start high(high+1)ltac:(lia)Prologue)ltac:(lia) (proj1 Geo)_ _ _ _ _ _)).
- destruct Geo as(_ & A & B & C & _);lia.
- intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry ltac:(lia)))))).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time))).
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(Yab(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YD in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
- refine(YbFQ input ctxt s0 k s high high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _
(Yblp input ctxt s0 k high high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
+ intros z((R & Link) & _).
exact(conj(proj1 R)(conj(Yd8 z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
intros x y j Past On Run Next(Lx & Hist) (Ly & _)Time Work Bank Keys Done _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Heads x Hist On ltac:(lia))as(_ & (Full & FloorX & Owner & Order) & _ & JournalX).
destruct(Yir start x bs tx msg fence first Full FloorX Owner)as(Res & Logs).
refine(YfDQ input ctxt s0 k high s bs tx msg fence first D Layout Up Sp Clean At
x y j Past On Run Next Time Bank Done Full FloorX Owner Order _).
refine(YbV7 start x y j bs pl rows n bo arr tx log buf msg fence first floor
Map(Qau.Yad _ _ _ D) (N.le_trans _ _ _ Sponge Low) (Journal x(Ycf s x Past))
(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ At(Ycf s x Past)))Bank Full Owner FloorX
(proj1(proj2(proj2(proj2(proj2(JournalX Past Lx x eq_refl))))))_
(proj2(proj1 Lx))Geo Run Next Done Keys
(Cases x y j Past On Run Next Lx Hist Ly Time Work Bank Full FloorX Owner Order Res Logs Done)).
destruct Geo as(_ & _ & _ & Limit & _);lia.
Qed.
End Driver.
End QuI.

Module QclW.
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


Import Qbdb Qbdc Qcp.


Import Qah QchD Qu7 QdR QeH Qbk Qfj.
Import Qbep Qem QbX QaA QCt Qa6 Qba QaZ Qaf QaB Qaz Qsw QaI QalC Qdm Qbz QaWI.
Import Qrk.
Import QchE QaD QcD QaT QaO QZ.
Import QY Qb1 Qwd QsJ QaNT Qa20 QaQ QdH Qfc QmN QaH Qbq QfU Qag Qay.
Import Qac.
Import QbXl Qcq QchB Qb9p QbSv QaE1 Q7u QbAq Qajb QcLP.
Import Qa16 Q17 Qaq.
Import QqJ Qi4 Qar.
Import QaPv QaY8 QdM.
Import Qaby Qb2 QbR QbM Qas Qm8 QAp QT QMu QU Qb7 QbH Qau QKt Qan Qaj Qej QI8 Qa0 QQ Qdy QqA Qab Qai Qn0 Qc1 QJ Qir Qqh Qe4 QRY QuF Qaa QN QG QUZ Qabs QQg Qad Qbl.
Import QrB QgD QaJZ Qg6 Qbxu QjX Qa1Q QRl QcC QNI QaQH QaPw QuI QdD Qccl.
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

 
Theorem YkdM input ctxt s0 k out sys sc lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys Yg0 sc ->lower<=clock sc ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
YcB sys bs ->
(exists b pl0,reached QG.entry_call start YaW b /\Ya b(strlit "pl")pl0) ->
Yau sc.
Proof.
intros D start Out Site U P W Time S CellFit Index(b & pl0 & Beacon & Pl).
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

destruct(YtK start sys mid lower M Base FreshSite U P Before Fresh)as(base & H & TsMid & _ & Dfresh & Bfresh & Older).
pose proof Group as(_ & _ & _ & _ & _ & _ & BsEnd0 & _ & _ & Ts0 & _).
rewrite Ts0 in TsMid;injection TsMid as <-.
pose proof(Ybe7 start sys mid lower M Base FreshSite U P Before Fresh)as LinkMid.
assert(Links:Yau mid).
{ apply LinkMid;intros block h1 Bg Hh;rewrite Stored in Bg;injection Bg as <-.
split;[lia|split;[|exact Index]].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-;lia. }
destruct(YaEF input ctxt s0 k b sys ext_body ent pl0 target lower D Beacon Pl At Origin Before U P Visit)
as(nib0 & N0 & Nlow & Sponge & _).
pose proof(YbRq start sys target M Base At Origin)as AlT.
destruct(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as(Ge & Ce).
pose proof(Ya4Y input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit KeyFit KeyEarly ltac:(lia)
AlT Lo Near Addr U P(Yb8 mid ent eq_refl Links)Call PostTime)as Post.
destruct(YGX bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Tables as(hr & oldr & freshr & Ptr & A & Hi & BsFit & TxFit & _).
destruct(Y05 sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start sc next M Base Full Hn)as Aln.
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbN _ _ _ _ From).
pose proof(QNI.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame ready sc hr next bs pl rows n bo arr tx log buf cell directory floor
Mr Tables Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H0=>Keep a H0)Keys)as(WGroup & _).
refine(Y3V ready sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Tables WGroup hr next Ptr Hn ltac:(lia)
Dom Byte _(Yb8 post ready eq_refl Post)).
intros h0 a0 E _ F;unfold Yo in Ptr,E;rewrite Ptr in E;injection E as <-;exact(Keep a0 F).
Qed.
End QclW.

Module QclX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbT Qcp QCy QY QT Qah Qb1 Qkj QU QaoK QaU8 QawZ QPB QVo QYN Qm7 QaYF Qy7 Qau QbC QaJ9 Qce Qayj Q57 QaZN Qan QZ Qap Qaj QaI QQ QLe QEH Qa6 Qab Qai Qbq Qjn QfU Qaf QJ QaW Qac QKy Qaa QN Qaq QiN QG QMt Qad Qbm Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yi5k input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
(j=168 \/j=176) ->Yf0 en(child+n2w j)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg(j-16)=Yj gate msg(j-16) /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:YVk j /\ j<>64 /\ j<>184)by(destruct J as[->| ->];unfold YVk;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w(j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(YaNR en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YamS copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YaNs en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykd en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YGr owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YQu en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Theorem Yi4R input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
(j=168 \/j=176) ->Yf0 en(child+n2w j)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yj ended msg(j-16)=Yj en msg(j-16) /\Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yi5k input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(MsgKeep & Held).
split.
{ change(Yj(Yl ended)msg(j-16)=Yj en msg(j-16));rewrite Final,Exit,Z.
change(Yj z msg(j-16)=Yj en msg(j-16));rewrite MsgKeep;unfold Yj;apply Obs.
left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QclX.

Module QcwK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QclX QbA Qcj QbW2 QaA QCy QY QT Qb1 Qkj Qwd Qau Qan QZ Qaj QFx QaI QQ QaQ Qa6 Qfc Qyu QmN Qab Qai Qbq QawS Qaf QagQ QJ QaW Qa5n Qac Qft Qaa QN QiN QG Qahn Qad Qbo QU5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yi5V input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->Ybf s child msg ->Yj post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj post msg 32=Word ptr) /\Ybf post child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run AtPost Links.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(Yahc sys s post(YN _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
pose proof(YbIp input ctxt s0 k s child D
(Yn _ _ _ _ _ _ Root(YpP s))(proj1(proj2 Layout)))as Height.
assert(Keep:forall finish,YAL false s finish t(ValWord child) ->
Yj finish child 16=Yj s child 16 ->Yj finish msg 32=Yj s msg 32 ->Ybf finish child msg ->Yj post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj post msg 32=Word ptr) /\Ybf post child msg).
{ intros finish(z & Site & Eq & Tail)S R Lk.
assert(z=post)by(exact(Yaif sys z post(YN _ _(proj1 M0)_ _ Sys)(Yn _ _ _ _ _ _ Child Site)AtPost));subst z.
split.
2:{ split;[|exact(Ym7 finish post child msg(f_equal fst Eq)Lk)].
destruct Inputs as(ptr & Low & High & _ & Field & _).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite <-Field,<-R;unfold Yj;now rewrite(f_equal fst Eq:memory post=memory finish). }
rewrite <-Height,<-S;unfold Yj;now rewrite(f_equal fst Eq:memory post=memory finish). }
destruct(YaWq s t(ValWord child)(proj1 M)Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Keep s Skip eq_refl eq_refl Links). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
assert(Args:YfK depth msg bs)by(unfold YfK,Yj in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YBJ s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yaj dispatch child 112 msg)by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfK dispatch msg bs)by(change(YfK(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcR dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite Frame;change(Yc8 depth child msg);unfold Yc8,Yj in *;now rewrite Mem,Gl. }
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Me);apply(Yca dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:Yf0 dispatch(child+n2w 168)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Keep finish Exit).
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:Yf0 dispatch(child+n2w j)%w).
{ apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YfcI input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }

- apply Words;cbn;auto.
- assert(O:Yf0 dispatch(child+n2w 112)%w).
{ apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yhfp input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys
(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval)as R32.
change(Yj(Yl finish)msg 32=Yj s msg 32);rewrite End;change(Yj ended msg 32=Yj s msg 32);rewrite R32.
change(Yj(Yl dispatch)msg 32=Yj s msg 32);rewrite Frame;unfold Yj;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem).
- assert(Pair:forall j,j=168 \/j=176 ->
Yj finish msg(j-16)=Yj s msg(j-16) /\Yj finish child j=Yj s child j).
{ intros j J.
assert(O:Yf0 dispatch(child+n2w j)%w).
{ apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(Yi4R input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys
(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord J O Eval)as(Wm & Wc).
unfold Yj in Wm,Wc|-*.
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Wm,Wc,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;auto. }
destruct(Pair 168(or_introl eq_refl))as(MA & CA).
destruct(Pair 176(or_intror eq_refl))as(MK & CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold Ybf,Y8;unfold Yj in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End QcwK.
